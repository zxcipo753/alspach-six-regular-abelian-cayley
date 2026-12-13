import AlspachSixReg.SpecGate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace AlspachSixReg

/-- The 18 non-elementary-2 finite abelian group models of order `5 ≤ w ≤ 16`, matching `verify_baseline.py`. -/
inductive SmallModel where
  | z5 | z6 | z7 | c2c4 | z8 | c3c3 | z9 | z10 | z11 | c2c6 | z12
  | z13 | z14 | z15 | c2c2c4 | c2c8 | c4c4 | z16
  deriving DecidableEq

def SmallModel.order : SmallModel → Nat
  | .z5 => 5 | .z6 => 6 | .z7 => 7 | .c2c4 => 8 | .z8 => 8
  | .c3c3 => 9 | .z9 => 9 | .z10 => 10 | .z11 => 11 | .c2c6 => 12 | .z12 => 12
  | .z13 => 13 | .z14 => 14 | .z15 => 15
  | .c2c2c4 => 16 | .c2c8 => 16 | .c4c4 => 16 | .z16 => 16

theorem SmallModel.order_pos (M : SmallModel) : 0 < M.order := by
  cases M <;> decide

private def add2 (d0 d1 a b : Nat) : Nat :=
  (a % d0 + b % d0) % d0 + d0 * ((a / d0 + b / d0) % d1)

private def add224 (a b : Nat) : Nat :=
  (a % 2 + b % 2) % 2 + 2 * (((a / 2) % 2 + (b / 2) % 2) % 2) + 4 * ((a / 4 + b / 4) % 4)

def SmallModel.addNat : SmallModel → Nat → Nat → Nat
  | .z5, a, b => (a + b) % 5
  | .z6, a, b => (a + b) % 6
  | .z7, a, b => (a + b) % 7
  | .c2c4, a, b => add2 2 4 a b
  | .z8, a, b => (a + b) % 8
  | .c3c3, a, b => add2 3 3 a b
  | .z9, a, b => (a + b) % 9
  | .z10, a, b => (a + b) % 10
  | .z11, a, b => (a + b) % 11
  | .c2c6, a, b => add2 2 6 a b
  | .z12, a, b => (a + b) % 12
  | .z13, a, b => (a + b) % 13
  | .z14, a, b => (a + b) % 14
  | .z15, a, b => (a + b) % 15
  | .c2c2c4, a, b => add224 a b
  | .c2c8, a, b => add2 2 8 a b
  | .c4c4, a, b => add2 4 4 a b
  | .z16, a, b => (a + b) % 16

theorem SmallModel.addNat_lt (M : SmallModel) (a b : Nat) : M.addNat a b < M.order := by
  cases M <;> simp only [SmallModel.addNat, SmallModel.order, add2, add224] <;> omega

def SmallModel.add (M : SmallModel) (x y : Fin M.order) : Fin M.order :=
  ⟨M.addNat x.val y.val, M.addNat_lt x.val y.val⟩

/-- A group isomorphism from a canonical `SmallModel` onto `G`. -/
structure ModelIso (M : SmallModel) (G : FinAbelianGroup) where
  f : Fin M.order → Fin G.order
  bij : IsBijective f
  hom : ∀ x y : Fin M.order, f (M.add x y) = G.add (f x) (f y)

namespace SmallClassify

def nsmul (G : FinAbelianGroup) : Nat → Fin G.order → Fin G.order
  | 0, _ => G.zero
  | k + 1, a => G.add a (nsmul G k a)

theorem nsmul_add (G : FinAbelianGroup) (m n : Nat) (a : Fin G.order) :
    nsmul G (m + n) a = G.add (nsmul G m a) (nsmul G n a) := by
  induction m with
  | zero => simp [nsmul, G.zero_add]
  | succ k ih => rw [Nat.succ_add, nsmul, ih, nsmul, G.add_assoc]

theorem nsmul_mul (G : FinAbelianGroup) (m n : Nat) (a : Fin G.order) :
    nsmul G (m * n) a = nsmul G m (nsmul G n a) := by
  induction m with
  | zero => simp [nsmul]
  | succ k ih => rw [Nat.succ_mul, Nat.add_comm, nsmul_add, nsmul, ih]

theorem nsmul_distrib (G : FinAbelianGroup) (k : Nat) (a b : Fin G.order) :
    nsmul G k (G.add a b) = G.add (nsmul G k a) (nsmul G k b) := by
  induction k with
  | zero => simp [nsmul, G.zero_add]
  | succ m ih =>
    simp only [nsmul, ih]
    rw [G.add_assoc, ← G.add_assoc b (nsmul G m a) (nsmul G m b),
        G.add_comm b (nsmul G m a), G.add_assoc (nsmul G m a) b (nsmul G m b), ← G.add_assoc]

theorem add_right_cancel (G : FinAbelianGroup) {x y z : Fin G.order}
    (h : G.add x z = G.add y z) : x = y := by
  rw [G.add_comm x z, G.add_comm y z] at h
  exact G.add_left_cancel h

theorem nsmul_zero_elem (G : FinAbelianGroup) (k : Nat) : nsmul G k G.zero = G.zero := by
  induction k with
  | zero => rfl
  | succ m ih => simp [nsmul, ih, G.zero_add]

theorem nsmul_mod (G : FinAbelianGroup) (d : Nat) (a : Fin G.order)
    (hd : nsmul G d a = G.zero) (k : Nat) :
    nsmul G (k % d) a = nsmul G k a := by
  have hdiv : d * (k / d) + k % d = k := Nat.div_add_mod k d
  have h1 : nsmul G (d * (k / d)) a = G.zero := by
    rw [Nat.mul_comm, nsmul_mul, hd, nsmul_zero_elem]
  have h2 := nsmul_add G (d * (k / d)) (k % d) a
  rw [hdiv, h1, G.zero_add] at h2
  exact h2.symm

/-- Pigeonhole on `Nat → Fin N`: any map hits a repeat within `0..N`. -/
private theorem pigeonhole (N : Nat) (f : Nat → Fin N) :
    ∃ i j : Nat, i < j ∧ j ≤ N ∧ f i = f j := by
  induction N with
  | zero => exact Fin.elim0 (f 0)
  | succ k ih =>
    by_cases hhit : ∃ i : Nat, i ≤ k + 1 ∧ (f i).val = k
    · obtain ⟨i₀, hi₀, hv₀⟩ := hhit
      by_cases hhit2 : ∃ j : Nat, j ≤ k + 1 ∧ j ≠ i₀ ∧ (f j).val = k
      · obtain ⟨j₀, hj₀, hne, hvj⟩ := hhit2
        have heq : f i₀ = f j₀ := Fin.ext (hv₀.trans hvj.symm)
        by_cases hlt : i₀ < j₀
        · exact ⟨i₀, j₀, hlt, hj₀, heq⟩
        · exact ⟨j₀, i₀, by omega, hi₀, heq.symm⟩
      · by_cases hk0 : k = 0
        · subst hk0
          exact ⟨0, 1, by omega, by omega, Fin.ext (by have := (f 0).isLt; have := (f 1).isLt; omega)⟩
        · have hkpos : 0 < k := by omega
          have hlt_all : ∀ t : Nat, t ≤ k → (f (if t < i₀ then t else t + 1)).val < k := by
            intro t ht
            have hne_k : (f (if t < i₀ then t else t + 1)).val ≠ k := fun heq =>
              hhit2 ⟨_, by split <;> omega, by split <;> omega, heq⟩
            have hlt' := (f (if t < i₀ then t else t + 1)).isLt
            omega
          let g' : Nat → Fin k := fun t =>
            if h : t ≤ k then ⟨(f (if t < i₀ then t else t + 1)).val, hlt_all t h⟩ else ⟨0, hkpos⟩
          obtain ⟨a, b, hab, hb, hgab⟩ := ih g'
          have ha : a ≤ k := by omega
          have hval : (g' a).val = (g' b).val := congrArg Fin.val hgab
          simp only [g', dite_eq_left ha, dite_eq_left hb] at hval
          exact ⟨if a < i₀ then a else a + 1, if b < i₀ then b else b + 1,
            by split <;> split <;> omega, by split <;> omega, Fin.ext hval⟩
    · by_cases hk0 : k = 0
      · subst hk0; exact False.elim (hhit ⟨0, by omega, by have := (f 0).isLt; omega⟩)
      · have hkpos : 0 < k := by omega
        have hlt_all : ∀ t : Nat, t ≤ k → (f t).val < k := by
          intro t ht
          have hne_k : (f t).val ≠ k := fun heq => hhit ⟨t, by omega, heq⟩
          have hlt' := (f t).isLt
          omega
        let g' : Nat → Fin k := fun t =>
          if h : t ≤ k then ⟨(f t).val, hlt_all t h⟩ else ⟨0, hkpos⟩
        obtain ⟨a, b, hab, hb, hgab⟩ := ih g'
        have ha : a ≤ k := by omega
        have hval : (g' a).val = (g' b).val := congrArg Fin.val hgab
        simp only [g', dite_eq_left ha, dite_eq_left hb] at hval
        exact ⟨a, b, hab, by omega, Fin.ext hval⟩

private theorem least_pos (P : Nat → Prop) (hex : ∃ m : Nat, 0 < m ∧ P m) :
    ∃ m : Nat, 0 < m ∧ P m ∧ ∀ k : Nat, 0 < k → k < m → ¬ P k := by
  classical
  obtain ⟨m, hmpos, hmP⟩ := hex
  have go : ∀ n : Nat, (∃ k : Nat, 0 < k ∧ k ≤ n ∧ P k) →
      ∃ m : Nat, 0 < m ∧ P m ∧ ∀ j : Nat, 0 < j → j < m → ¬ P j := by
    intro n
    induction n with
    | zero => rintro ⟨k, hk1, hk2, _⟩; omega
    | succ r ih =>
      intro hex'
      by_cases hprev : ∃ k : Nat, 0 < k ∧ k ≤ r ∧ P k
      · exact ih hprev
      · obtain ⟨k, hk1, hk2, hkP⟩ := hex'
        have hkr : k = r + 1 := by
          by_cases hle : k ≤ r
          · exact False.elim (hprev ⟨k, hk1, hle, hkP⟩)
          · omega
        subst hkr
        exact ⟨r + 1, by omega, hkP, fun j hj1 hj2 hjP => hprev ⟨j, hj1, by omega, hjP⟩⟩
  exact go m ⟨m, hmpos, Nat.le_refl m, hmP⟩

private theorem ord_exists (G : FinAbelianGroup) (x : Fin G.order) :
    ∃ m : Nat, 0 < m ∧ nsmul G m x = G.zero ∧
      ∀ k : Nat, 0 < k → k < m → nsmul G k x ≠ G.zero :=
  least_pos (fun k => nsmul G k x = G.zero) (by
    obtain ⟨i, j, hij, _, heq⟩ := pigeonhole G.order (fun k => nsmul G k x)
    refine ⟨j - i, by omega, ?_⟩
    have hsum : nsmul G j x = G.add (nsmul G i x) (nsmul G (j - i) x) := by
      rw [← nsmul_add, show i + (j - i) = j by omega]
    rw [← heq] at hsum
    exact (G.add_left_cancel ((G.add_zero (nsmul G i x)).trans hsum)).symm)

/-- Element order in `G` (least positive `d` with `nsmul G d x = G.zero`). -/
noncomputable def ord (G : FinAbelianGroup) (x : Fin G.order) : Nat :=
  Classical.choose (ord_exists G x)

theorem ord_spec (G : FinAbelianGroup) (x : Fin G.order) :
    0 < ord G x ∧ nsmul G (ord G x) x = G.zero ∧
    ∀ k : Nat, 0 < k → k < ord G x → nsmul G k x ≠ G.zero :=
  Classical.choose_spec (ord_exists G x)

theorem ord_dvd_of_nsmul_zero (G : FinAbelianGroup) (x : Fin G.order) {k : Nat}
    (hk : nsmul G k x = G.zero) : ord G x ∣ k := by
  have hsp := ord_spec G x
  have hrem : nsmul G (k % ord G x) x = G.zero := by
    rw [nsmul_mod G (ord G x) x hsp.2.1 k]; exact hk
  have hmod0 : k % ord G x = 0 := by
    by_cases h0 : k % ord G x = 0
    · exact h0
    · exact False.elim (hsp.2.2 (k % ord G x) (by omega) (Nat.mod_lt k hsp.1) hrem)
  exact Nat.dvd_of_mod_eq_zero hmod0

theorem nsmul_inj_lt_ord (G : FinAbelianGroup) (x : Fin G.order) {i j : Nat}
    (hi : i < ord G x) (hj : j < ord G x) (heq : nsmul G i x = nsmul G j x) : i = j := by
  have hsp := ord_spec G x
  by_cases hle : i ≤ j
  · by_cases he : i = j
    · exact he
    · exfalso
      have hsum : nsmul G j x = G.add (nsmul G i x) (nsmul G (j - i) x) := by
        rw [← nsmul_add, show i + (j - i) = j by omega]
      rw [← heq] at hsum
      have hz := (G.add_left_cancel ((G.add_zero (nsmul G i x)).trans hsum)).symm
      exact hsp.2.2 (j - i) (by omega) (by omega) hz
  · exfalso
    have hsum : nsmul G i x = G.add (nsmul G j x) (nsmul G (i - j) x) := by
      rw [← nsmul_add, show j + (i - j) = i by omega]
    rw [heq] at hsum
    have hz := (G.add_left_cancel ((G.add_zero (nsmul G j x)).trans hsum)).symm
    exact hsp.2.2 (i - j) (by omega) (by omega) hz

/-- Bijection between two `Fin` types implies equal sizes. -/
theorem fin_card_le_of_inj {m n : Nat} (f : Fin m → Fin n) (hf : Function.Injective f) : m ≤ n := by
  have hnd : ((List.finRange m).map f).Nodup :=
    List.Pairwise.map f (fun _ _ hne heq => hne (hf heq)) (List.nodup_finRange m)
  have hsub : (List.finRange m).map f ⊆ List.finRange n := fun _ _ => List.mem_finRange _
  have hle := hnd.length_le_of_subset hsub
  simp only [List.length_map, List.length_finRange] at hle
  exact hle

/-- An injective map `Fin n → Fin n` is bijective. -/
theorem fin_bij_of_inj {n : Nat} (f : Fin n → Fin n) (hf : Function.Injective f) : IsBijective f := by
  refine ⟨fun _ _ h => hf h, ?_⟩
  intro y
  classical
  apply Classical.byContradiction
  intro hno
  have hnd : (y :: (List.finRange n).map f).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.Pairwise.map f (fun _ _ hne heq => hne (hf heq)) (List.nodup_finRange n)⟩
    intro hmem
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem
    exact hno ⟨x, hx⟩
  have hsub : y :: (List.finRange n).map f ⊆ List.finRange n := fun _ _ => List.mem_finRange _
  have hle := hnd.length_le_of_subset hsub
  simp only [List.length_cons, List.length_map, List.length_finRange] at hle
  omega

theorem fin_bij_of_inj_eq {m n : Nat} (hmn : m = n) (f : Fin m → Fin n)
    (hf : Function.Injective f) : IsBijective f := by
  subst hmn; exact fin_bij_of_inj f hf

/-- Subgroup membership predicate closed under `0`, `add`, `neg`. -/
structure Subgrp (G : FinAbelianGroup) where
  mem : Fin G.order → Prop
  zero_mem : mem G.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (G.add x y)
  neg_mem : ∀ {x}, mem x → mem (G.neg x)

/-- Lagrange's theorem: if a subgroup has `d` elements (witnessed by a bijection `Fin d → Sub`), then `d ∣ G.order`. -/
theorem lagrange_subgrp (G : FinAbelianGroup) (H : Subgrp G) {d : Nat}
    (e : Fin d → Fin G.order) (he_inj : Function.Injective e)
    (he_mem : ∀ i, H.mem (e i)) (he_onto : ∀ x, H.mem x → ∃ i, e i = x) :
    d ∣ G.order := by
  classical
  -- Build a maximal list of coset representatives `rs : List (Fin G.order)`
  -- whose cosets `r + H` are pairwise disjoint and cover `Fin G.order`.
  have cover_aux : ∀ (l : List (Fin G.order)),
      ∃ rs : List (Fin G.order),
        (∀ x ∈ l, ∃ r ∈ rs, H.mem (G.add x (G.neg r))) ∧
        rs.Pairwise (fun r1 r2 => ¬ H.mem (G.add r1 (G.neg r2))) := by
    intro l
    induction l with
    | nil => exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil⟩
    | cons a rest ih =>
      obtain ⟨rs, hcov, hpw⟩ := ih
      by_cases ha : ∃ r ∈ rs, H.mem (G.add a (G.neg r))
      · refine ⟨rs, fun x hx => ?_, hpw⟩
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact ha
        · exact hcov x hrest
      · refine ⟨a :: rs, fun x hx => ?_, List.Pairwise.cons ?_ hpw⟩
        · rcases List.mem_cons.mp hx with rfl | hrest
          · exact ⟨x, List.mem_cons_self .., by rw [G.add_right_neg]; exact H.zero_mem⟩
          · obtain ⟨r, hr, hmem⟩ := hcov x hrest
            exact ⟨r, List.mem_cons_of_mem _ hr, hmem⟩
        · intro r hr hmem
          exact ha ⟨r, hr, hmem⟩
  obtain ⟨rs, hcov, hpw⟩ := cover_aux (List.finRange G.order)
  let k := rs.length
  let φ : Fin (k * d) → Fin G.order := fun idx =>
    have hk : 0 < k := by
      have h0 : ∃ r ∈ rs, H.mem (G.add G.zero (G.neg r)) := hcov G.zero (List.mem_finRange _)
      obtain ⟨r, hr, _⟩ := h0
      have := List.length_pos_of_mem hr; omega
    have hd : 0 < d := by
      obtain ⟨i, _⟩ := he_onto G.zero H.zero_mem; exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    let q := idx.val / d
    let rem := idx.val % d
    have hq : q < k := (Nat.div_lt_iff_lt_mul hd).mpr idx.isLt
    G.add (rs.get ⟨q, hq⟩) (e ⟨rem, Nat.mod_lt _ hd⟩)
  have hd_pos : 0 < d := by
    obtain ⟨i, _⟩ := he_onto G.zero H.zero_mem; exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    let q1 := u.val / d; let r1 := u.val % d
    let q2 := v.val / d; let r2 := v.val % d
    have hq1 : q1 < k := (Nat.div_lt_iff_lt_mul hd_pos).mpr u.isLt
    have hq2 : q2 < k := (Nat.div_lt_iff_lt_mul hd_pos).mpr v.isLt
    have h1 : G.add (rs.get ⟨q1, hq1⟩) (e ⟨r1, Nat.mod_lt _ hd_pos⟩) =
              G.add (rs.get ⟨q2, hq2⟩) (e ⟨r2, Nat.mod_lt _ hd_pos⟩) := huv
    have hdiff : G.add (rs.get ⟨q1, hq1⟩) (G.neg (rs.get ⟨q2, hq2⟩)) =
        G.add (e ⟨r2, Nat.mod_lt _ hd_pos⟩) (G.neg (e ⟨r1, Nat.mod_lt _ hd_pos⟩)) := by
      have h2 := congrArg (fun z => G.add z (G.add (G.neg (rs.get ⟨q2, hq2⟩)) (G.neg (e ⟨r1, Nat.mod_lt _ hd_pos⟩)))) h1
      -- Simplify both sides using associativity and commutativity
      have lhs_eq : G.add (G.add (rs.get ⟨q1, hq1⟩) (e ⟨r1, Nat.mod_lt _ hd_pos⟩))
          (G.add (G.neg (rs.get ⟨q2, hq2⟩)) (G.neg (e ⟨r1, Nat.mod_lt _ hd_pos⟩))) =
          G.add (rs.get ⟨q1, hq1⟩) (G.neg (rs.get ⟨q2, hq2⟩)) := by
        rw [G.add_assoc, ← G.add_assoc (e _) (G.neg (rs.get _)), G.add_comm (e _) (G.neg (rs.get _)),
            G.add_assoc (G.neg (rs.get _)), G.add_right_neg, G.add_zero]
      have rhs_eq : G.add (G.add (rs.get ⟨q2, hq2⟩) (e ⟨r2, Nat.mod_lt _ hd_pos⟩))
          (G.add (G.neg (rs.get ⟨q2, hq2⟩)) (G.neg (e ⟨r1, Nat.mod_lt _ hd_pos⟩))) =
          G.add (e ⟨r2, Nat.mod_lt _ hd_pos⟩) (G.neg (e ⟨r1, Nat.mod_lt _ hd_pos⟩)) := by
        rw [G.add_comm (rs.get ⟨q2, hq2⟩), G.add_assoc, ← G.add_assoc (rs.get ⟨q2, hq2⟩),
            G.add_right_neg, G.zero_add]
      rw [lhs_eq, rhs_eq] at h2
      exact h2
    have hmem_diff : H.mem (G.add (rs.get ⟨q1, hq1⟩) (G.neg (rs.get ⟨q2, hq2⟩))) := by
      rw [hdiff]; exact H.add_mem (he_mem _) (H.neg_mem (he_mem _))
    have hq_eq : q1 = q2 := by
      by_cases hlt : q1 < q2
      · exfalso
        exact (List.pairwise_iff_getElem.mp hpw) q1 q2 hq1 hq2 hlt hmem_diff
      · by_cases hgt : q2 < q1
        · exfalso
          have hmem_rev : H.mem (G.add (rs.get ⟨q2, hq2⟩) (G.neg (rs.get ⟨q1, hq1⟩))) := by
            have hneg := H.neg_mem hmem_diff
            have heqn : G.neg (G.add (rs.get ⟨q1, hq1⟩) (G.neg (rs.get ⟨q2, hq2⟩))) =
                G.add (rs.get ⟨q2, hq2⟩) (G.neg (rs.get ⟨q1, hq1⟩)) := by
              apply G.add_left_cancel (x := G.add (rs.get ⟨q1, hq1⟩) (G.neg (rs.get ⟨q2, hq2⟩)))
              rw [G.add_right_neg, G.add_assoc, ← G.add_assoc (G.neg (rs.get ⟨q2, hq2⟩)),
                  G.add_comm (G.neg (rs.get ⟨q2, hq2⟩)), G.add_right_neg, G.zero_add, G.add_right_neg]
            rw [heqn] at hneg; exact hneg
          exact (List.pairwise_iff_getElem.mp hpw) q2 q1 hq2 hq1 hgt hmem_rev
        · omega
    have hr_eq : r1 = r2 := by
      have h1' : G.add (rs.get ⟨q1, hq1⟩) (e ⟨r1, Nat.mod_lt _ hd_pos⟩) =
                 G.add (rs.get ⟨q1, hq1⟩) (e ⟨r2, Nat.mod_lt _ hd_pos⟩) := by
        simpa only [hq_eq] using h1
      exact congrArg Fin.val (he_inj (G.add_left_cancel h1'))
    apply Fin.ext
    have hu_div : d * q1 + r1 = u.val := Nat.div_add_mod u.val d
    have hv_div : d * q2 + r2 = v.val := Nat.div_add_mod v.val d
    rw [← hu_div, ← hv_div, hq_eq, hr_eq]
  have hφ_surj : ∀ y : Fin G.order, ∃ u : Fin (k * d), φ u = y := by
    intro y
    obtain ⟨r, hr, hmem⟩ := hcov y (List.mem_finRange y)
    obtain ⟨⟨q, hq⟩, hget⟩ := List.mem_iff_get.mp hr
    obtain ⟨i, hi⟩ := he_onto (G.add y (G.neg r)) hmem
    have hlt : q * d + i.val < k * d := by
      have h1 : (q + 1) * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      have := i.isLt; omega
    refine ⟨⟨q * d + i.val, hlt⟩, ?_⟩
    have hdiv : (q * d + i.val) / d = q := by
      rw [Nat.mul_comm, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
    have hmod : (q * d + i.val) % d = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    dsimp only [φ]
    have hq' : (⟨(q * d + i.val) / d, (Nat.div_lt_iff_lt_mul hd_pos).mpr hlt⟩ : Fin k) = ⟨q, hq⟩ := Fin.ext hdiv
    have hi' : (⟨(q * d + i.val) % d, Nat.mod_lt _ hd_pos⟩ : Fin d) = i := Fin.ext hmod
    rw [hq', hi', hget, hi, G.add_comm r (G.add y (G.neg r)), G.add_assoc,
        G.add_comm (G.neg r) r, G.add_right_neg, G.add_zero]
  have hle1 : k * d ≤ G.order := fin_card_le_of_inj φ hφ_inj
  have hle2 : G.order ≤ k * d := by
    let ψ : Fin G.order → Fin (k * d) := fun y => Classical.choose (hφ_surj y)
    have hψ_inj : Function.Injective ψ := fun y1 y2 h => by
      have h1 : φ (ψ y1) = y1 := Classical.choose_spec (hφ_surj y1)
      have h2 : φ (ψ y2) = y2 := Classical.choose_spec (hφ_surj y2)
      rw [← h1, ← h2, h]
    exact fin_card_le_of_inj ψ hψ_inj
  exact ⟨k, by rw [Nat.mul_comm]; omega⟩

/-- Lagrange for a cyclic subgroup: `ord G x ∣ G.order`. -/
theorem ord_dvd_order (G : FinAbelianGroup) (x : Fin G.order) : ord G x ∣ G.order := by
  have hsp := ord_spec G x
  let H : Subgrp G := {
    mem := fun y => ∃ i : Fin (ord G x), nsmul G i.val x = y
    zero_mem := ⟨⟨0, hsp.1⟩, rfl⟩
    add_mem := by
      rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
      refine ⟨⟨(i.val + j.val) % ord G x, Nat.mod_lt _ hsp.1⟩, ?_⟩
      rw [nsmul_mod G (ord G x) x hsp.2.1, nsmul_add]
    neg_mem := by
      rintro _ ⟨i, rfl⟩
      refine ⟨⟨(ord G x - i.val) % ord G x, Nat.mod_lt _ hsp.1⟩, ?_⟩
      rw [nsmul_mod G (ord G x) x hsp.2.1]
      apply G.add_left_cancel (x := nsmul G i.val x)
      rw [G.add_right_neg, ← nsmul_add, show i.val + (ord G x - i.val) = ord G x by have := i.isLt; omega, hsp.2.1]
  }
  exact lagrange_subgrp G H (fun i => nsmul G i.val x)
    (fun i j h => Fin.ext (nsmul_inj_lt_ord G x i.isLt j.isLt h))
    (fun i => ⟨i, rfl⟩) (fun _ h => h)

/-- Element of order `d` exists if `x` has order `k * d`. -/
theorem elem_of_dvd_ord (G : FinAbelianGroup) (x : Fin G.order) {d : Nat}
    (hd0 : 0 < d) (hd : d ∣ ord G x) : ∃ y : Fin G.order, ord G y = d := by
  obtain ⟨k, hk⟩ := hd
  have hsp := ord_spec G x
  refine ⟨nsmul G k x, ?_⟩
  have hz : nsmul G d (nsmul G k x) = G.zero := by
    rw [← nsmul_mul, ← hk]; exact hsp.2.1
  have hdvd : ord G (nsmul G k x) ∣ d := ord_dvd_of_nsmul_zero G _ hz
  have hle : ord G (nsmul G k x) ≤ d := Nat.le_of_dvd hd0 hdvd
  have hge : d ≤ ord G (nsmul G k x) := by
    have hsp' := ord_spec G (nsmul G k x)
    have hz2 : nsmul G (ord G (nsmul G k x) * k) x = G.zero := by
      rw [nsmul_mul]; exact hsp'.2.1
    have hdvd2 : ord G x ∣ ord G (nsmul G k x) * k := ord_dvd_of_nsmul_zero G x hz2
    have hpos : 0 < ord G (nsmul G k x) * k := Nat.mul_pos hsp'.1 (by
      by_cases hk0 : k = 0
      · subst hk0; simp at hk; omega
      · omega)
    have hle2 : d * k ≤ ord G (nsmul G k x) * k := by
      rw [← hk]; exact Nat.le_of_dvd hpos hdvd2
    exact Nat.le_of_mul_le_mul_right hle2 (by
      by_cases hk0 : k = 0
      · subst hk0; simp at hk; omega
      · omega)
  omega

/-- Product of coprime-order elements has order `ord a * ord b`. -/
theorem ord_add_coprime (G : FinAbelianGroup) (a b : Fin G.order)
    (hcop : Nat.gcd (ord G a) (ord G b) = 1) :
    ord G (G.add a b) = ord G a * ord G b := by
  have ha := ord_spec G a
  have hb := ord_spec G b
  have hz : nsmul G (ord G a * ord G b) (G.add a b) = G.zero := by
    rw [nsmul_distrib, Nat.mul_comm (ord G a), nsmul_mul, ha.2.1, nsmul_zero_elem,
        Nat.mul_comm (ord G b), nsmul_mul, hb.2.1, nsmul_zero_elem, G.zero_add]
  have hdvd1 : ord G (G.add a b) ∣ ord G a * ord G b := ord_dvd_of_nsmul_zero G _ hz
  have hsp := ord_spec G (G.add a b)
  have ha_dvd : ord G a ∣ ord G (G.add a b) := by
    have hz1 : nsmul G (ord G b * ord G (G.add a b)) a = G.zero := by
      have h1 : nsmul G (ord G b * ord G (G.add a b)) (G.add a b) = G.zero := by
        rw [nsmul_mul, hsp.2.1, nsmul_zero_elem]
      rw [nsmul_distrib] at h1
      have h2 : nsmul G (ord G b * ord G (G.add a b)) b = G.zero := by
        rw [Nat.mul_comm, nsmul_mul, hb.2.1, nsmul_zero_elem]
      rw [h2, G.add_zero] at h1
      exact h1
    have hd1 : ord G a ∣ ord G b * ord G (G.add a b) := ord_dvd_of_nsmul_zero G a hz1
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop hd1
  have hb_dvd : ord G b ∣ ord G (G.add a b) := by
    have hz2 : nsmul G (ord G a * ord G (G.add a b)) b = G.zero := by
      have h1 : nsmul G (ord G a * ord G (G.add a b)) (G.add a b) = G.zero := by
        rw [nsmul_mul, hsp.2.1, nsmul_zero_elem]
      rw [nsmul_distrib] at h1
      have h2 : nsmul G (ord G a * ord G (G.add a b)) a = G.zero := by
        rw [Nat.mul_comm, nsmul_mul, ha.2.1, nsmul_zero_elem]
      rw [h2, G.zero_add] at h1
      exact h1
    have hd2 : ord G b ∣ ord G a * ord G (G.add a b) := ord_dvd_of_nsmul_zero G b hz2
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hcop) hd2
  have hmul_dvd : ord G a * ord G b ∣ ord G (G.add a b) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop ha_dvd hb_dvd
  exact Nat.dvd_antisymm hdvd1 hmul_dvd

/-- Direct sum `⟨a⟩ ⊕ ⟨b⟩` of size `d1 * d2` when `⟨a⟩ ∩ ⟨b⟩ = {0}` and `ord a = d1`, `ord b = d2`. -/
theorem direct_sum2_inj (G : FinAbelianGroup) (a b : Fin G.order) (d1 d2 : Nat)
    (ha : ord G a = d1) (hb : ord G b = d2)
    (hinter : ∀ i j : Nat, i < d1 → j < d2 → nsmul G i a = nsmul G j b → i = 0 ∧ j = 0) :
    Function.Injective (fun p : Fin d1 × Fin d2 => G.add (nsmul G p.1.val a) (nsmul G p.2.val b)) := by
  intro ⟨i1, j1⟩ ⟨i2, j2⟩ h
  dsimp only at h
  have hord_a := ord_spec G a
  have hord_b := ord_spec G b
  have h1 : nsmul G ((i1.val + (d1 - i2.val)) % d1) a = nsmul G ((j2.val + (d2 - j1.val)) % d2) b := by
    rw [nsmul_mod G d1 a (ha ▸ hord_a.2.1), nsmul_mod G d2 b (hb ▸ hord_b.2.1), nsmul_add, nsmul_add]
    have hneg_a : nsmul G (d1 - i2.val) a = G.neg (nsmul G i2.val a) := by
      apply G.add_left_cancel (x := nsmul G i2.val a)
      rw [G.add_right_neg, ← nsmul_add, show i2.val + (d1 - i2.val) = d1 by have := i2.isLt; omega, ← ha, hord_a.2.1]
    have hneg_b : nsmul G (d2 - j1.val) b = G.neg (nsmul G j1.val b) := by
      apply G.add_left_cancel (x := nsmul G j1.val b)
      rw [G.add_right_neg, ← nsmul_add, show j1.val + (d2 - j1.val) = d2 by have := j1.isLt; omega, ← hb, hord_b.2.1]
    rw [hneg_a, hneg_b]
    have hstep := congrArg (fun z => G.add z (G.add (G.neg (nsmul G i2.val a)) (G.neg (nsmul G j1.val b)))) h
    have hl : G.add (G.add (nsmul G i1.val a) (nsmul G j1.val b))
        (G.add (G.neg (nsmul G i2.val a)) (G.neg (nsmul G j1.val b))) =
        G.add (nsmul G i1.val a) (G.neg (nsmul G i2.val a)) := by
      rw [G.add_assoc, ← G.add_assoc (nsmul G j1.val b), G.add_comm (nsmul G j1.val b),
          G.add_assoc (G.neg (nsmul G i2.val a)), G.add_right_neg, G.add_zero]
    have hr : G.add (G.add (nsmul G i2.val a) (nsmul G j2.val b))
        (G.add (G.neg (nsmul G i2.val a)) (G.neg (nsmul G j1.val b))) =
        G.add (nsmul G j2.val b) (G.neg (nsmul G j1.val b)) := by
      rw [G.add_comm (nsmul G i2.val a), G.add_assoc, ← G.add_assoc (nsmul G i2.val a),
          G.add_right_neg, G.zero_add]
    rw [hl, hr] at hstep
    exact hstep
  have hd1 : 0 < d1 := ha ▸ hord_a.1
  have hd2 : 0 < d2 := hb ▸ hord_b.1
  have ⟨hi0, hj0⟩ := hinter _ _ (Nat.mod_lt _ hd1) (Nat.mod_lt _ hd2) h1
  have mod_diff_eq : ∀ {d x y : Nat}, x < d → y < d → (x + (d - y)) % d = 0 → x = y := by
    intro d x y hx hy hm
    by_cases hle : y ≤ x
    · have h1 : (x + (d - y)) % d = x - y := by
        rw [show x + (d - y) = (x - y) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : (x + (d - y)) % d = x + (d - y) := Nat.mod_eq_of_lt (by omega)
      omega
  have hi_eq : i1.val = i2.val := mod_diff_eq i1.isLt i2.isLt hi0
  have hj_eq : j1.val = j2.val := (mod_diff_eq j2.isLt j1.isLt hj0).symm
  exact Prod.ext (Fin.ext hi_eq) (Fin.ext hj_eq)

/-- Helper to construct a cyclic `ModelIso` when `ord G x = M.order` and `M.addNat a b = (a + b) % M.order`. -/
theorem mkCyclicIso (M : SmallModel) (G : FinAbelianGroup) (x : Fin G.order)
    (hord : ord G x = M.order) (hG : G.order = M.order)
    (hadd : ∀ a b : Nat, M.addNat a b = (a + b) % M.order) :
    Nonempty (ModelIso M G) := by
  let f : Fin M.order → Fin G.order := fun i => nsmul G i.val x
  have hf_inj : Function.Injective f := fun i j hij =>
    Fin.ext (nsmul_inj_lt_ord G x (by have := i.isLt; omega) (by have := j.isLt; omega) hij)
  have hf_bij : IsBijective f := fin_bij_of_inj_eq hG.symm f hf_inj
  refine ⟨{ f := f, bij := hf_bij, hom := fun i j => ?_ }⟩
  dsimp only [f, SmallModel.add]
  rw [hadd, nsmul_mod G M.order x (hord ▸ (ord_spec G x).2.1), nsmul_add]

/-- Helper to construct a 2-factor `ModelIso` for `C_{d0} × C_{d1}` (`v = a + d0 * b`). -/
theorem mkProd2Iso (M : SmallModel) (d0 d1 : Nat) (G : FinAbelianGroup) (a b : Fin G.order)
    (hd0 : 0 < d0) (hMord : M.order = d0 * d1) (hG : G.order = M.order)
    (hadd : ∀ x y : Nat, M.addNat x y = add2 d0 d1 x y)
    (ha : ord G a = d0) (hb : ord G b = d1)
    (hinter : ∀ i j : Nat, i < d0 → j < d1 → nsmul G i a = nsmul G j b → i = 0 ∧ j = 0) :
    Nonempty (ModelIso M G) := by
  let f : Fin M.order → Fin G.order := fun idx =>
    G.add (nsmul G (idx.val % d0) a) (nsmul G (idx.val / d0) b)
  have h_inj_p := direct_sum2_inj G a b d0 d1 ha hb hinter
  have hf_inj : Function.Injective f := by
    intro u v huv
    have hu1 : u.val / d0 < d1 := by
      have hlt : u.val < d0 * d1 := hMord ▸ u.isLt
      exact (Nat.div_lt_iff_lt_mul hd0).mpr (by rw [Nat.mul_comm]; exact hlt)
    have hv1 : v.val / d0 < d1 := by
      have hlt : v.val < d0 * d1 := hMord ▸ v.isLt
      exact (Nat.div_lt_iff_lt_mul hd0).mpr (by rw [Nat.mul_comm]; exact hlt)
    have hp := h_inj_p (a₁ := (⟨u.val % d0, Nat.mod_lt _ hd0⟩, ⟨u.val / d0, hu1⟩))
                       (a₂ := (⟨v.val % d0, Nat.mod_lt _ hd0⟩, ⟨v.val / d0, hv1⟩)) huv
    have hmod : u.val % d0 = v.val % d0 := congrArg (fun p => p.1.val) hp
    have hdiv : u.val / d0 = v.val / d0 := congrArg (fun p => p.2.val) hp
    apply Fin.ext
    rw [← Nat.div_add_mod u.val d0, ← Nat.div_add_mod v.val d0, hdiv, hmod]
  have hf_bij : IsBijective f := fin_bij_of_inj_eq hG.symm f hf_inj
  refine ⟨{ f := f, bij := hf_bij, hom := fun x y => ?_ }⟩
  dsimp only [f, SmallModel.add]
  rw [hadd, add2]
  have hm : ((x.val % d0 + y.val % d0) % d0 + d0 * ((x.val / d0 + y.val / d0) % d1)) % d0 =
      (x.val % d0 + y.val % d0) % d0 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  have hd : ((x.val % d0 + y.val % d0) % d0 + d0 * ((x.val / d0 + y.val / d0) % d1)) / d0 =
      (x.val / d0 + y.val / d0) % d1 := by
    rw [Nat.add_comm, Nat.mul_add_div hd0, Nat.div_eq_of_lt (Nat.mod_lt _ hd0), Nat.add_zero]
  rw [hm, hd, nsmul_mod G d0 a (ha ▸ (ord_spec G a).2.1),
      nsmul_mod G d1 b (hb ▸ (ord_spec G b).2.1), nsmul_add, nsmul_add]
  rw [G.add_assoc, ← G.add_assoc (nsmul G (y.val % d0) a), G.add_comm (nsmul G (y.val % d0) a),
      G.add_assoc (nsmul G (x.val / d0) b), ← G.add_assoc]

/-- Helper to construct `ModelIso .c2c2c4 G` from `a, b` of order 2 and `c` of order 4. -/
theorem mkC2C2C4Iso (G : FinAbelianGroup) (a b c : Fin G.order) (hG : G.order = 16)
    (ha : ord G a = 2) (hb : ord G b = 2) (hc : ord G c = 4)
    (hinter : ∀ i j k : Nat, i < 2 → j < 2 → k < 4 →
      G.add (nsmul G i a) (G.add (nsmul G j b) (nsmul G k c)) = G.zero → i = 0 ∧ j = 0 ∧ k = 0) :
    Nonempty (ModelIso .c2c2c4 G) := by
  let f : Fin 16 → Fin G.order := fun idx =>
    G.add (nsmul G (idx.val % 2) a)
      (G.add (nsmul G ((idx.val / 2) % 2) b) (nsmul G (idx.val / 4) c))
  have ha2 : nsmul G 2 a = G.zero := ha ▸ (ord_spec G a).2.1
  have hb2 : nsmul G 2 b = G.zero := hb ▸ (ord_spec G b).2.1
  have hc4 : nsmul G 4 c = G.zero := hc ▸ (ord_spec G c).2.1
  have hhom : ∀ x y : Fin 16, f (SmallModel.c2c2c4.add x y) = G.add (f x) (f y) := by
    intro x y
    dsimp only [f, SmallModel.add, SmallModel.addNat, add224]
    have h0 : ((x.val % 2 + y.val % 2) % 2 + 2 * (((x.val / 2) % 2 + (y.val / 2) % 2) % 2) +
        4 * ((x.val / 4 + y.val / 4) % 4)) % 2 = (x.val % 2 + y.val % 2) % 2 := by omega
    have h1 : (((x.val % 2 + y.val % 2) % 2 + 2 * (((x.val / 2) % 2 + (y.val / 2) % 2) % 2) +
        4 * ((x.val / 4 + y.val / 4) % 4)) / 2) % 2 = ((x.val / 2) % 2 + (y.val / 2) % 2) % 2 := by omega
    have h2 : ((x.val % 2 + y.val % 2) % 2 + 2 * (((x.val / 2) % 2 + (y.val / 2) % 2) % 2) +
        4 * ((x.val / 4 + y.val / 4) % 4)) / 4 = (x.val / 4 + y.val / 4) % 4 := by omega
    rw [h0, h1, h2, nsmul_mod G 2 a ha2, nsmul_mod G 2 b hb2, nsmul_mod G 4 c hc4,
        nsmul_add, nsmul_add, nsmul_add]
    have sw : ∀ p q r s : Fin G.order, G.add (G.add p q) (G.add r s) = G.add (G.add p r) (G.add q s) :=
      fun p q r s => by rw [G.add_assoc, ← G.add_assoc q r s, G.add_comm q r, G.add_assoc r q s, ← G.add_assoc]
    rw [sw (nsmul G ((x.val / 2) % 2) b), sw (nsmul G (x.val % 2) a)]
  have hneg : ∀ y : Fin 16, ∃ y' : Fin 16, SmallModel.c2c2c4.add y y' = ⟨0, by decide⟩ := by
    intro y
    refine ⟨⟨(2 - y.val % 2) % 2 + 2 * ((2 - (y.val / 2) % 2) % 2) + 4 * ((4 - y.val / 4) % 4), by omega⟩, ?_⟩
    apply Fin.ext; dsimp only [SmallModel.add, SmallModel.addNat, add224]; have := y.isLt; omega
  have hf0 : f ⟨0, by decide⟩ = G.zero := by simp [f, nsmul, G.zero_add]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    obtain ⟨y', hy'⟩ := hneg y
    have hzero : f (SmallModel.c2c2c4.add x y') = G.zero := by
      rw [hhom, hxy, ← hhom, hy', hf0]
    let z := SmallModel.c2c2c4.add x y'
    have hz_lt : z.val < 16 := z.isLt
    have ⟨h0, h1, h2⟩ := hinter (z.val % 2) ((z.val / 2) % 2) (z.val / 4)
      (by omega) (by omega) (by omega) hzero
    have hz0 : z = ⟨0, by decide⟩ := Fin.ext (by change z.val = 0; omega)
    have hadd_inv : ∀ a b : Fin 16,
        SmallModel.c2c2c4.add a y' = ⟨0, by decide⟩ →
        SmallModel.c2c2c4.add b y' = ⟨0, by decide⟩ → a = b := by
      intro a b ha' hb'
      have ha1 := congrArg Fin.val ha'; have hb1 := congrArg Fin.val hb'
      dsimp only [SmallModel.add, SmallModel.addNat, add224] at ha1 hb1
      apply Fin.ext; have := a.isLt; have := b.isLt; have := y'.isLt; omega
    exact hadd_inv x y hz0 hy'
  have hf_bij : IsBijective f := fin_bij_of_inj_eq hG.symm f hf_inj
  exact ⟨{ f := f, bij := hf_bij, hom := hhom }⟩

/-- Existence of an element of maximal order `e` in `G`. -/
theorem max_order_elem (G : FinAbelianGroup) :
    ∃ x : Fin G.order, ∀ y : Fin G.order, ord G y ≤ ord G x := by
  have go : ∀ l : List (Fin G.order), l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, ord G y ≤ ord G x := by
    intro l
    induction l with
    | nil => intro h; exact False.elim (h rfl)
    | cons a rest ih =>
      intro _
      cases rest with
      | nil => exact ⟨a, List.mem_cons_self .., fun y hy => by
          rcases List.mem_cons.mp hy with rfl | h
          · exact Nat.le_refl _
          · exact False.elim (List.not_mem_nil h)⟩
      | cons b bs =>
        obtain ⟨m, hm, hmax⟩ := ih (by intro h; exact List.cons_ne_nil b bs h)
        by_cases hle : ord G a ≤ ord G m
        · refine ⟨m, List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hrest
          · exact hle
          · exact hmax y hrest
        · refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hrest
          · exact Nat.le_refl _
          · exact Nat.le_trans (hmax y hrest) (by omega)
  have hne : List.finRange G.order ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [List.length_finRange, List.length_nil] at hl
    have := G.order_pos; omega
  obtain ⟨x, _, hmax⟩ := go (List.finRange G.order) hne
  exact ⟨x, fun y => hmax y (List.mem_finRange y)⟩

/-- For `G.order ≤ 16`, if `x` has maximal order `e`, then `ord G y ∣ e` for EVERY `y`. -/
theorem ord_dvd_max_small (G : FinAbelianGroup) (h16 : G.order ≤ 16)
    (x : Fin G.order) (hmax : ∀ y : Fin G.order, ord G y ≤ ord G x) :
    ∀ y : Fin G.order, ord G y ∣ ord G x := by
  intro y
  have hx := ord_spec G x
  have hy := ord_spec G y
  have hxle : ord G x ≤ 16 := Nat.le_trans (Nat.le_of_dvd G.order_pos (ord_dvd_order G x)) h16
  have hyle : ord G y ≤ ord G x := hmax y
  -- If `ord y ∤ ord x`, find a prime power `p^k ∣ ord y` with `p^k ∤ ord x`;
  -- then `ord x = p^a * m` (`a < k`, `p ∤ m`), giving an element of order `p^k * m > ord x`!
  by_cases hdvd : ord G y ∣ ord G x
  · exact hdvd
  · exfalso
    have hfin : ∀ a b : Fin 17, 1 ≤ a.val → 1 ≤ b.val → b.val ≤ a.val → ¬ (b.val ∣ a.val) →
        ∃ d1 d2 : Fin 17, 0 < d1.val ∧ d1.val ∣ b.val ∧ 0 < d2.val ∧ d2.val ∣ a.val ∧
          Nat.gcd d1.val d2.val = 1 ∧ a.val < d1.val * d2.val := by
      decide
    obtain ⟨d1, d2, hd1p, hd1b, hd2p, hd2a, hcop, hgt⟩ :=
      hfin ⟨ord G x, by omega⟩ ⟨ord G y, by omega⟩ hx.1 hy.1 hyle hdvd
    obtain ⟨y1, hy1⟩ := elem_of_dvd_ord G y hd1p hd1b
    obtain ⟨x2, hx2⟩ := elem_of_dvd_ord G x hd2p hd2a
    have hord_sum := ord_add_coprime G y1 x2 (by rw [hy1, hx2]; exact hcop)
    rw [hy1, hx2] at hord_sum
    have hle := hmax (G.add y1 x2)
    change ord G x < d1.val * d2.val at hgt
    omega

/-- Element outside a proper subgroup of size `< G.order`. -/
theorem exists_not_in_img {G : FinAbelianGroup} {d : Nat} (hd : d < G.order) (f : Fin d → Fin G.order) :
    ∃ y : Fin G.order, ∀ i : Fin d, f i ≠ y := by
  classical
  apply Classical.byContradiction
  intro hno
  have hsub : List.finRange G.order ⊆ (List.finRange d).map f := by
    intro y _
    have hex : ∃ i : Fin d, f i = y := Classical.byContradiction fun h => hno ⟨y, fun i hi => h ⟨i, hi⟩⟩
    obtain ⟨i, rfl⟩ := hex
    exact List.mem_map_of_mem (List.mem_finRange i)
  have hle := (List.nodup_finRange G.order).length_le_of_subset hsub
  simp only [List.length_finRange, List.length_map] at hle
  omega

/-- Auxiliary: if `e = ord G x` has `2 * e = G.order` and `∀ y, nsmul G e y = G.zero`,
    and `e` is even (specifically `e ∈ {4, 6, 8}`), then `G ≅ C_2 × C_e`. -/
private theorem split_index_two (M : SmallModel) (e : Nat) (G : FinAbelianGroup)
    (he_pos : 0 < e) (hMord : M.order = 2 * e) (hG : G.order = M.order)
    (hadd : ∀ a b : Nat, M.addNat a b = add2 2 e a b)
    (x : Fin G.order) (hx : ord G x = e)
    (hexp : ∀ y : Fin G.order, nsmul G e y = G.zero)
    (he_even : e = 4 ∨ e = 6 ∨ e = 8) :
    Nonempty (ModelIso M G) := by
  -- Pick y ∉ ⟨x⟩. Since |G| = 2*e, 2*y ∈ ⟨x⟩ (if 2*y ∉ ⟨x⟩, then y and 2*y are in the SAME non-trivial coset,
  -- so y = 2*y - y ∈ ⟨x⟩, contradiction!).
  obtain ⟨y, hy_out⟩ := exists_not_in_img (by omega : e < G.order) (fun i : Fin e => nsmul G i.val x)
  have hmem_or : ∀ z : Fin G.order, (∃ i : Fin e, nsmul G i.val x = z) ∨
      (∃ i : Fin e, G.add y (nsmul G i.val x) = z) := by
    let φ : Fin (2 * e) → Fin G.order := fun idx =>
      if idx.val < e then nsmul G idx.val x else G.add y (nsmul G (idx.val - e) x)
    have hφ_inj : Function.Injective φ := by
      intro u v huv
      by_cases hu : u.val < e <;> by_cases hv : v.val < e
      · simp only [φ, ite_eq_left hu, ite_eq_left hv] at huv
        exact Fin.ext (nsmul_inj_lt_ord G x (hx ▸ hu) (hx ▸ hv) huv)
      · simp only [φ, ite_eq_left hu, ite_eq_right hv] at huv
        exfalso
        have h1 : y = nsmul G ((u.val + (e - (v.val - e))) % e) x := by
          have hxe : nsmul G e x = G.zero := hx ▸ (ord_spec G x).2.1
          rw [nsmul_mod G e x hxe, nsmul_add]
          apply add_right_cancel G (z := nsmul G (v.val - e) x)
          rw [G.add_assoc, ← nsmul_add,
              show (e - (v.val - e)) + (v.val - e) = e by have := v.isLt; omega,
              hxe, G.add_zero]
          exact huv.symm
        exact hy_out ⟨(u.val + (e - (v.val - e))) % e, Nat.mod_lt _ he_pos⟩ h1.symm
      · simp only [φ, ite_eq_right hu, ite_eq_left hv] at huv
        exfalso
        have h1 : y = nsmul G ((v.val + (e - (u.val - e))) % e) x := by
          have hxe : nsmul G e x = G.zero := hx ▸ (ord_spec G x).2.1
          rw [nsmul_mod G e x hxe, nsmul_add]
          apply add_right_cancel G (z := nsmul G (u.val - e) x)
          rw [G.add_assoc, ← nsmul_add,
              show (e - (u.val - e)) + (u.val - e) = e by have := u.isLt; omega,
              hxe, G.add_zero]
          exact huv
        exact hy_out ⟨(v.val + (e - (u.val - e))) % e, Nat.mod_lt _ he_pos⟩ h1.symm
      · simp only [φ, ite_eq_right hu, ite_eq_right hv] at huv
        have h2 := G.add_left_cancel huv
        have h3 := nsmul_inj_lt_ord G x (by have := u.isLt; omega) (by have := v.isLt; omega) h2
        exact Fin.ext (by omega)
    have hφ_bij : IsBijective φ := fin_bij_of_inj_eq (by omega) φ hφ_inj
    intro z
    obtain ⟨i, hi⟩ := hφ_bij.2 z
    by_cases hlt : i.val < e
    · simp only [φ, ite_eq_left hlt] at hi; exact Or.inl ⟨⟨i.val, hlt⟩, hi⟩
    · simp only [φ, ite_eq_right hlt] at hi; exact Or.inr ⟨⟨i.val - e, by have := i.isLt; omega⟩, hi⟩
  -- Hence 2•y ∈ ⟨x⟩
  have h2y_in : ∃ k : Fin e, nsmul G k.val x = G.add y y := by
    rcases hmem_or (G.add y y) with h | ⟨i, hi⟩
    · exact h
    · exfalso
      have h1 : G.add y (nsmul G i.val x) = G.add y y := hi
      exact hy_out i (G.add_left_cancel h1)
  obtain ⟨k, hk⟩ := h2y_in
  -- Notice `k.val` must be EVEN! Because `nsmul G (e / 2) (G.add y y) = nsmul G e y = 0`,
  -- so `nsmul G ((e / 2) * k.val) x = 0`, so `e ∣ (e / 2) * k.val`, so `2 ∣ k.val`!
  have hk_even : k.val % 2 = 0 := by
    have hhalf : nsmul G (e / 2 * k.val) x = G.zero := by
      rw [nsmul_mul, hk]
      have h2y : nsmul G (e / 2) (G.add y y) = nsmul G (e / 2 * 2) y := by
        rw [nsmul_mul]; simp [nsmul, G.add_zero]
      rw [h2y, show e / 2 * 2 = e by omega]
      exact hexp y
    have hdvd : e ∣ e / 2 * k.val := by have h0 := ord_dvd_of_nsmul_zero G x hhalf; rw [hx] at h0; exact h0
    obtain ⟨m, hm⟩ := hdvd
    rcases he_even with rfl | rfl | rfl <;> omega
  -- Set a = y - (k/2)•x = y + (e - k/2)•x; then a ∉ ⟨x⟩ and 2•a = 0 (so ord a = 2)!
  let a := G.add y (nsmul G (e - k.val / 2) x)
  have ha_out : ∀ i : Fin e, nsmul G i.val x ≠ a := by
    intro i hi
    have h1 : y = nsmul G ((i.val + k.val / 2) % e) x := by
      have hxe : nsmul G e x = G.zero := hx ▸ (ord_spec G x).2.1
      rw [nsmul_mod G e x hxe, nsmul_add]
      apply add_right_cancel G (z := nsmul G (e - k.val / 2) x)
      rw [G.add_assoc, ← nsmul_add, show k.val / 2 + (e - k.val / 2) = e by have := k.isLt; omega,
          hxe, G.add_zero]
      exact hi.symm
    exact hy_out ⟨(i.val + k.val / 2) % e, Nat.mod_lt _ he_pos⟩ h1.symm
  have ha2 : G.add a a = G.zero := by
    dsimp only [a]
    rw [G.add_assoc, ← G.add_assoc (nsmul G (e - k.val / 2) x) y, G.add_comm (nsmul G (e - k.val / 2) x) y,
        G.add_assoc y, ← G.add_assoc, ← hk, ← nsmul_add, ← nsmul_add]
    have hsum : k.val + (e - k.val / 2 + (e - k.val / 2)) = 2 * e := by have := k.isLt; omega
    have hxe : nsmul G e x = G.zero := hx ▸ (ord_spec G x).2.1
    rw [hsum, nsmul_mul, hxe, nsmul_zero_elem]
  have ha_ne0 : a ≠ G.zero := fun hz => ha_out ⟨0, he_pos⟩ hz.symm
  have ha_ord : ord G a = 2 := by
    have hsp := ord_spec G a
    have hdvd : ord G a ∣ 2 := ord_dvd_of_nsmul_zero G a (by simp [nsmul, G.add_zero, ha2])
    have hne1 : ord G a ≠ 1 := fun h1 => by
      have hz := hsp.2.1; rw [h1] at hz; simp [nsmul, G.add_zero] at hz; exact ha_ne0 hz
    have hle : ord G a ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  refine mkProd2Iso M 2 e G a x (by decide) hMord hG hadd ha_ord hx ?_
  intro i j hi hj heq
  have hi0 : i = 0 := by
    by_cases h0 : i = 0
    · exact h0
    · have hi1 : i = 1 := by omega
      subst hi1; simp [nsmul, G.add_zero] at heq
      exact False.elim (ha_out ⟨j, hj⟩ heq.symm)
  subst hi0
  simp only [nsmul] at heq
  have hj0 : j = 0 := (nsmul_inj_lt_ord G x (by omega) (by omega) (show nsmul G 0 x = nsmul G j x from heq)).symm
  exact ⟨rfl, hj0⟩

/-- Auxiliary: if `e = 3` and `∀ y, 3•y = 0` and `G.order = 9`, then `G ≅ C_3 × C_3`. -/
private theorem split_c3c3 (G : FinAbelianGroup) (hG : G.order = 9)
    (x : Fin G.order) (hx : ord G x = 3)
    (hexp : ∀ y : Fin G.order, nsmul G 3 y = G.zero) :
    Nonempty (ModelIso .c3c3 G) := by
  obtain ⟨y, hy_out⟩ := exists_not_in_img (by omega : 3 < G.order) (fun i : Fin 3 => nsmul G i.val x)
  have hy_ne0 : y ≠ G.zero := fun h => hy_out ⟨0, by decide⟩ h.symm
  have hy_ord : ord G y = 3 := by
    have hdvd : ord G y ∣ 3 := ord_dvd_of_nsmul_zero G y (hexp y)
    have hsp := ord_spec G y
    have hne1 : ord G y ≠ 1 := fun h1 => by
      have hz := hsp.2.1; rw [h1] at hz; simp [nsmul, G.add_zero] at hz; exact hy_ne0 hz
    have hle : ord G y ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hmod : 3 % ord G y = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hfin3 : ∀ d : Fin 4, 1 ≤ d.val → 3 % d.val = 0 → d.val = 1 ∨ d.val = 3 := by decide
    have h13 := hfin3 ⟨ord G y, by omega⟩ hsp.1 hmod
    change ord G y = 1 ∨ ord G y = 3 at h13; omega
  refine mkProd2Iso .c3c3 3 3 G x y (by decide) rfl hG (fun _ _ => rfl) hx hy_ord ?_
  intro i j hi hj heq
  by_cases hj0 : j = 0
  · subst hj0; simp only [nsmul] at heq
    exact ⟨nsmul_inj_lt_ord G x (hx ▸ hi) (hx ▸ (by decide : 0 < 3)) heq, rfl⟩
  · exfalso
    -- Since j ∈ {1, 2}, 2*j ≡ 1 or 2 mod 3, so y = nsmul (if j=1 then i else 2*i) x ∈ ⟨x⟩!
    have h1 : j = 1 ∨ j = 2 := by omega
    rcases h1 with rfl | rfl
    · simp [nsmul, G.add_zero] at heq; exact hy_out ⟨i, hi⟩ heq
    · have h2 := congrArg (fun z => nsmul G 2 z) heq
      rw [← nsmul_mul, ← nsmul_mul, ← nsmul_mod G 3 y (hexp y) (2 * 2),
          show 2 * 2 % 3 = 1 by decide, ← nsmul_mod G 3 x (hx ▸ (ord_spec G x).2.1) (2 * i)] at h2
      simp only [nsmul, G.add_zero] at h2
      exact hy_out ⟨(2 * i) % 3, Nat.mod_lt _ (by decide)⟩ h2

/-- Auxiliary: if `e = 4` and `∀ y, 4•y = 0` and `G.order = 16`, then `G ≅ C_2×C_2×C_4` or `C_4×C_4`. -/
private theorem split_order16_exp4 (G : FinAbelianGroup) (hG : G.order = 16)
    (x : Fin G.order) (hx : ord G x = 4)
    (hexp : ∀ y : Fin G.order, nsmul G 4 y = G.zero) :
    Nonempty (ModelIso .c2c2c4 G) ∨ Nonempty (ModelIso .c4c4 G) := by
  -- Helper: if some y has ord y = 4 and ⟨x⟩ ∩ ⟨y⟩ = {0}, then G ≅ C_4 × C_4!
  have mk44 : ∀ y : Fin G.order, (∀ i : Fin 4, nsmul G i.val x ≠ G.add y y) →
      Nonempty (ModelIso .c4c4 G) := by
    intro y h2y_out
    have hy2_ne0 : G.add y y ≠ G.zero := fun h => h2y_out ⟨0, by decide⟩ h.symm
    have hy_ord : ord G y = 4 := by
      have hdvd : ord G y ∣ 4 := ord_dvd_of_nsmul_zero G y (hexp y)
      have hsp := ord_spec G y
      have hne1 : ord G y ≠ 1 := fun h1 => by
        have hz := hsp.2.1; rw [h1] at hz; simp [nsmul, G.add_zero] at hz
        rw [hz, G.zero_add] at hy2_ne0; exact hy2_ne0 rfl
      have hne2 : ord G y ≠ 2 := fun h2 => by
        have hz := hsp.2.1; rw [h2] at hz; simp [nsmul, G.add_zero] at hz; exact hy2_ne0 hz
      have hle : ord G y ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      have hmod : 4 % ord G y = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hfin4 : ∀ d : Fin 5, 1 ≤ d.val → 4 % d.val = 0 → d.val = 1 ∨ d.val = 2 ∨ d.val = 4 := by decide
      have h124 := hfin4 ⟨ord G y, by omega⟩ hsp.1 hmod
      change ord G y = 1 ∨ ord G y = 2 ∨ ord G y = 4 at h124
      omega
    refine mkProd2Iso .c4c4 4 4 G x y (by decide) rfl hG (fun _ _ => rfl) hx hy_ord ?_
    intro i j hi hj heq
    have hj0 : j = 0 := by
      by_cases h0 : j = 0
      · exact h0
      · exfalso
        have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj123 with rfl | rfl | rfl
        · have h2 := congrArg (fun z => nsmul G 2 z) heq
          rw [← nsmul_mul, ← nsmul_mod G 4 x (hx ▸ (ord_spec G x).2.1)] at h2
          simp only [nsmul, G.add_zero] at h2
          exact h2y_out ⟨(2 * i) % 4, Nat.mod_lt _ (by decide)⟩ h2
        · simp only [nsmul, G.add_zero] at heq
          exact h2y_out ⟨i, hi⟩ heq
        · have h2 := congrArg (fun z => nsmul G 2 z) heq
          rw [← nsmul_mul, ← nsmul_mul, ← nsmul_mod G 4 y (hexp y) (2 * 3),
              show 2 * 3 % 4 = 2 by decide, ← nsmul_mod G 4 x (hx ▸ (ord_spec G x).2.1)] at h2
          simp only [nsmul, G.add_zero] at h2
          exact h2y_out ⟨(2 * i) % 4, Nat.mod_lt _ (by decide)⟩ h2
    subst hj0; simp only [nsmul] at heq
    exact ⟨nsmul_inj_lt_ord G x (hx ▸ hi) (hx ▸ (by decide : 0 < 4)) heq, rfl⟩
  by_cases hex44 : ∃ y : Fin G.order, ∀ i : Fin 4, nsmul G i.val x ≠ G.add y y
  · obtain ⟨y, hy⟩ := hex44; exact Or.inr (mk44 y hy)
  · -- For EVERY y, 2•y ∈ ⟨x⟩ (hence 2•y ∈ {0, 2•x})!
    have h2_in_x : ∀ y : Fin G.order, G.add y y = G.zero ∨ G.add y y = nsmul G 2 x := by
      intro y
      have hex : ∃ i : Fin 4, nsmul G i.val x = G.add y y :=
        Classical.byContradiction fun h => hex44 ⟨y, fun i hi => h ⟨i, hi⟩⟩
      obtain ⟨i, hi⟩ := hex
      have h4 : nsmul G (2 * i.val) x = G.zero := by
        rw [nsmul_mul, hi]
        have h1 : nsmul G 2 (G.add y y) = nsmul G 4 y := by simp [nsmul, G.add_zero, G.add_assoc]
        rw [h1]; exact hexp y
      have hdvd : 4 ∣ 2 * i.val := by have h0 := ord_dvd_of_nsmul_zero G x h4; rw [hx] at h0; exact h0
      have hmod : (2 * i.val) % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hi_cases : i.val = 0 ∨ i.val = 2 := by have := i.isLt; omega
      rcases hi_cases with h0 | h2
      · rw [h0] at hi; exact Or.inl hi.symm
      · rw [h2] at hi; exact Or.inr hi.symm
    -- Pick y₁ ∉ ⟨x⟩; adjust by x if 2•y₁ = 2•x so a ∉ ⟨x⟩ has ord a = 2!
    obtain ⟨y1, hy1_out⟩ := exists_not_in_img (by omega : 4 < G.order) (fun i : Fin 4 => nsmul G i.val x)
    have ha_ex : ∃ a : Fin G.order, (∀ i : Fin 4, nsmul G i.val x ≠ a) ∧ G.add a a = G.zero := by
      rcases h2_in_x y1 with h0 | h2
      · exact ⟨y1, hy1_out, h0⟩
      · refine ⟨G.add y1 x, ?_, ?_⟩
        · intro i hi
          have h1 : y1 = nsmul G ((i.val + 3) % 4) x := by
            have hx4 : nsmul G 4 x = G.zero := hx ▸ (ord_spec G x).2.1
            rw [nsmul_mod G 4 x hx4, nsmul_add]
            apply add_right_cancel G (z := x)
            rw [G.add_assoc, show G.add (nsmul G 3 x) x = nsmul G 4 x by
                  rw [G.add_comm]; rfl, hx4, G.add_zero]
            exact hi.symm
          exact hy1_out ⟨(i.val + 3) % 4, Nat.mod_lt _ (by decide)⟩ h1.symm
        · rw [G.add_assoc, ← G.add_assoc x y1 x, G.add_comm x y1, G.add_assoc y1 x x, ← G.add_assoc, h2]
          have h4x : G.add (nsmul G 2 x) (G.add x x) = nsmul G 4 x := by simp [nsmul, G.add_zero, G.add_assoc]
          rw [h4x, ← hx, (ord_spec G x).2.1]
    obtain ⟨a, ha_out, ha2⟩ := ha_ex
    have ha_ord : ord G a = 2 := by
      have hdvd : ord G a ∣ 2 := ord_dvd_of_nsmul_zero G a (by simp [nsmul, G.add_zero, ha2])
      have hsp := ord_spec G a
      have hne1 : ord G a ≠ 1 := fun h1 => by
        have hz := hsp.2.1; rw [h1] at hz; simp [nsmul, G.add_zero] at hz; exact ha_out ⟨0, by decide⟩ hz.symm
      have hle : ord G a ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    -- Now pick z ∉ ⟨a, x⟩ (8 elements); adjust by x if 2•z = 2•x so b ∉ ⟨a, x⟩ has ord b = 2!
    let spanAX : Fin 8 → Fin G.order := fun idx => G.add (nsmul G (idx.val % 2) a) (nsmul G (idx.val / 2) x)
    obtain ⟨z, hz_out⟩ := exists_not_in_img (by omega : 8 < G.order) spanAX
    have hb_ex : ∃ b : Fin G.order, (∀ idx : Fin 8, spanAX idx ≠ b) ∧ G.add b b = G.zero := by
      rcases h2_in_x z with h0 | h2
      · exact ⟨z, hz_out, h0⟩
      · refine ⟨G.add z x, ?_, ?_⟩
        · intro idx hidx
          have h1 : spanAX ⟨idx.val % 2 + 2 * ((idx.val / 2 + 3) % 4), by omega⟩ = z := by
            dsimp only [spanAX]
            have hm : (idx.val % 2 + 2 * ((idx.val / 2 + 3) % 4)) % 2 = idx.val % 2 := by omega
            have hd : (idx.val % 2 + 2 * ((idx.val / 2 + 3) % 4)) / 2 = (idx.val / 2 + 3) % 4 := by omega
            rw [hm, hd, nsmul_mod G 4 x (hx ▸ (ord_spec G x).2.1), nsmul_add]
            have hx4 : nsmul G 4 x = G.zero := hx ▸ (ord_spec G x).2.1
            apply add_right_cancel G (z := x)
            rw [G.add_assoc, G.add_assoc, show G.add (nsmul G 3 x) x = nsmul G 4 x by rw [G.add_comm]; rfl,
                hx4, G.add_zero]
            exact hidx
          exact hz_out _ h1
        · rw [G.add_assoc, ← G.add_assoc x z x, G.add_comm x z, G.add_assoc z x x, ← G.add_assoc, h2]
          have h4x : G.add (nsmul G 2 x) (G.add x x) = nsmul G 4 x := by simp [nsmul, G.add_zero, G.add_assoc]
          rw [h4x, ← hx, (ord_spec G x).2.1]
    obtain ⟨b, hb_out, hb2⟩ := hb_ex
    have hb_ord : ord G b = 2 := by
      have hdvd : ord G b ∣ 2 := ord_dvd_of_nsmul_zero G b (by simp [nsmul, G.add_zero, hb2])
      have hsp := ord_spec G b
      have hne1 : ord G b ≠ 1 := fun h1 => by
        have hz := hsp.2.1; rw [h1] at hz; simp [nsmul, G.add_zero] at hz
        exact hb_out ⟨0, by decide⟩ (by simp [spanAX, nsmul, G.zero_add, hz])
      have hle : ord G b ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    refine Or.inl (mkC2C2C4Iso G a b x hG ha_ord hb_ord hx ?_)
    intro i j k hi hj hk heq
    have hj0 : j = 0 := by
      by_cases h0 : j = 0
      · exact h0
      · have hj1 : j = 1 := by omega
        subst hj1; exfalso
        have h1 : spanAX ⟨i + 2 * k, by omega⟩ = b := by
          dsimp only [spanAX]
          have hm : (i + 2 * k) % 2 = i := by omega
          have hd : (i + 2 * k) / 2 = k := by omega
          rw [hm, hd]
          apply add_right_cancel G (z := b)
          have hzero : G.add (nsmul G i a) (G.add b (nsmul G k x)) = G.zero := by
            simpa [nsmul, G.add_zero] using heq
          rw [hb2, G.add_assoc, G.add_comm (nsmul G k x) b]
          exact hzero
        exact hb_out _ h1
    subst hj0
    simp only [nsmul, G.zero_add] at heq
    have hi0 : i = 0 := by
      by_cases h0 : i = 0
      · exact h0
      · have hi1 : i = 1 := by omega
        subst hi1; exfalso
        have h1 : nsmul G ((4 - k) % 4) x = a := by
          rw [nsmul_mod G 4 x (hx ▸ (ord_spec G x).2.1)]
          apply add_right_cancel G (z := nsmul G k x)
          rw [← nsmul_add, show (4 - k) + k = 4 by omega, ← hx, (ord_spec G x).2.1]
          simpa [nsmul, G.add_zero] using heq.symm
        exact ha_out ⟨(4 - k) % 4, Nat.mod_lt _ (by decide)⟩ h1
    subst hi0
    simp only [nsmul, G.zero_add] at heq
    have hk0 : k = 0 := nsmul_inj_lt_ord G x (hx ▸ hk) (hx ▸ (by decide : 0 < 4)) heq
    exact ⟨rfl, rfl, hk0⟩

/-- Helper: if `∀ y, p • y = 0` for prime `p ∈ {3, 5, 7}` and `p < G.order`, then `p * p ∣ G.order`. -/
private theorem prime_exp_sq_dvd (G : FinAbelianGroup) (p : Nat)
    (hp : p = 3 ∨ p = 5 ∨ p = 7) (hlt : p < G.order)
    (x : Fin G.order) (hx : ord G x = p)
    (hexp : ∀ y : Fin G.order, nsmul G p y = G.zero) :
    p * p ∣ G.order := by
  have hp_pos : 0 < p := by omega
  obtain ⟨y, hy_out⟩ := exists_not_in_img hlt (fun i : Fin p => nsmul G i.val x)
  have hy_ne0 : y ≠ G.zero := fun h => hy_out ⟨0, hp_pos⟩ h.symm
  have hy_ord : ord G y = p := by
    have hdvd : ord G y ∣ p := ord_dvd_of_nsmul_zero G y (hexp y)
    have hsp := ord_spec G y
    have hne1 : ord G y ≠ 1 := fun h1 => by
      have hz := hsp.2.1; rw [h1] at hz; simp [nsmul, G.add_zero] at hz; exact hy_ne0 hz
    have hle : ord G y ≤ p := Nat.le_of_dvd hp_pos hdvd
    have hmod : p % ord G y = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hfin : ∀ pp d : Fin 8, (pp.val = 3 ∨ pp.val = 5 ∨ pp.val = 7) → 1 ≤ d.val → d.val ≤ pp.val → pp.val % d.val = 0 → d.val = 1 ∨ d.val = pp.val := by decide
    have h1p := hfin ⟨p, by omega⟩ ⟨ord G y, by omega⟩ hp hsp.1 hle hmod
    change ord G y = 1 ∨ ord G y = p at h1p; omega
  have hinter : ∀ i j : Nat, i < p → j < p → nsmul G i x = nsmul G j y → i = 0 ∧ j = 0 := by
    intro i j hi hj heq
    by_cases hj0 : j = 0
    · subst hj0; simp only [nsmul] at heq
      exact ⟨nsmul_inj_lt_ord G x (hx ▸ hi) (hx ▸ hp_pos) heq, rfl⟩
    · exfalso
      have hinv : ∃ inv : Nat, (inv * j) % p = 1 := by
        have hfin : ∀ pp jj : Fin 8, (pp.val = 3 ∨ pp.val = 5 ∨ pp.val = 7) → 0 < jj.val → jj.val < pp.val →
            ∃ inv : Fin 8, inv.val < pp.val ∧ (inv.val * jj.val) % pp.val = 1 := by decide
        have hlt_p8 : p < 8 := by rcases hp with rfl | rfl | rfl <;> omega
        obtain ⟨inv, _, h1⟩ := hfin ⟨p, hlt_p8⟩ ⟨j, Nat.lt_trans hj hlt_p8⟩ hp (Nat.pos_of_ne_zero hj0) hj
        change (inv.val * j) % p = 1 at h1
        exact ⟨inv, h1⟩
      obtain ⟨inv, hinv⟩ := hinv
      have h2 := congrArg (fun z => nsmul G inv z) heq
      rw [← nsmul_mul, ← nsmul_mul, ← nsmul_mod G p y (hexp y) (inv * j), hinv,
          ← nsmul_mod G p x (hx ▸ (ord_spec G x).2.1) (inv * i)] at h2
      simp only [nsmul, G.add_zero] at h2
      exact hy_out ⟨(inv * i) % p, Nat.mod_lt _ hp_pos⟩ h2
  let H : Subgrp G := {
    mem := fun z => ∃ idx : Fin (p * p), G.add (nsmul G (idx.val % p) x) (nsmul G (idx.val / p) y) = z
    zero_mem := ⟨⟨0, Nat.mul_pos hp_pos hp_pos⟩, by simp [nsmul, G.zero_add]⟩
    add_mem := by
      rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
      have hlt' : (u.val % p + v.val % p) % p + p * ((u.val / p + v.val / p) % p) < p * p := by
        have h1 := Nat.mod_lt (u.val % p + v.val % p) hp_pos
        have h2 := Nat.mod_lt (u.val / p + v.val / p) hp_pos
        have h3 : ((u.val / p + v.val / p) % p + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ p] at h3; omega
      refine ⟨⟨_, hlt'⟩, ?_⟩
      have hm : ((u.val % p + v.val % p) % p + p * ((u.val / p + v.val / p) % p)) % p =
          (u.val % p + v.val % p) % p := by rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
      have hd : ((u.val % p + v.val % p) % p + p * ((u.val / p + v.val / p) % p)) / p =
          (u.val / p + v.val / p) % p := by
        rw [Nat.add_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (Nat.mod_lt _ hp_pos), Nat.add_zero]
      rw [hm, hd, nsmul_mod G p x (hx ▸ (ord_spec G x).2.1), nsmul_mod G p y (hexp y),
          nsmul_add, nsmul_add, G.add_assoc, ← G.add_assoc (nsmul G (v.val % p) x),
          G.add_comm (nsmul G (v.val % p) x), G.add_assoc (nsmul G (u.val / p) y), ← G.add_assoc]
    neg_mem := by
      rintro _ ⟨u, rfl⟩
      have hlt' : (p - u.val % p) % p + p * ((p - u.val / p) % p) < p * p := by
        have h1 := Nat.mod_lt (p - u.val % p) hp_pos
        have h2 := Nat.mod_lt (p - u.val / p) hp_pos
        have h3 : ((p - u.val / p) % p + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ p] at h3; omega
      refine ⟨⟨_, hlt'⟩, ?_⟩
      have hm : ((p - u.val % p) % p + p * ((p - u.val / p) % p)) % p = (p - u.val % p) % p := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
      have hd : ((p - u.val % p) % p + p * ((p - u.val / p) % p)) / p = (p - u.val / p) % p := by
        rw [Nat.add_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (Nat.mod_lt _ hp_pos), Nat.add_zero]
      rw [hm, hd, nsmul_mod G p x (hx ▸ (ord_spec G x).2.1), nsmul_mod G p y (hexp y)]
      apply G.add_left_cancel (x := G.add (nsmul G (u.val % p) x) (nsmul G (u.val / p) y))
      rw [G.add_right_neg, G.add_assoc, ← G.add_assoc (nsmul G (u.val / p) y),
          G.add_comm (nsmul G (u.val / p) y), G.add_assoc (nsmul G (p - u.val % p) x),
          ← G.add_assoc, ← nsmul_add, ← nsmul_add]
      have hu1 : u.val % p < p := Nat.mod_lt _ hp_pos
      have hu2 : u.val / p < p := (Nat.div_lt_iff_lt_mul hp_pos).mpr u.isLt
      have hxp : nsmul G p x = G.zero := hx ▸ (ord_spec G x).2.1
      rw [show u.val % p + (p - u.val % p) = p by omega,
          show u.val / p + (p - u.val / p) = p by omega,
          hxp, hexp y, G.zero_add]
  }
  have hinj_p := direct_sum2_inj G x y p p hx hy_ord hinter
  refine lagrange_subgrp G H (fun idx => G.add (nsmul G (idx.val % p) x) (nsmul G (idx.val / p) y))
    (fun u v huv => ?_) (fun i => ⟨i, rfl⟩) (fun _ h => h)
  have hu2 : u.val / p < p := (Nat.div_lt_iff_lt_mul hp_pos).mpr u.isLt
  have hv2 : v.val / p < p := (Nat.div_lt_iff_lt_mul hp_pos).mpr v.isLt
  have hp' := hinj_p (a₁ := (⟨u.val % p, Nat.mod_lt _ hp_pos⟩, ⟨u.val / p, hu2⟩))
                     (a₂ := (⟨v.val % p, Nat.mod_lt _ hp_pos⟩, ⟨v.val / p, hv2⟩)) huv
  have h1 : u.val % p = v.val % p := congrArg (fun q => q.1.val) hp'
  have h2 : u.val / p = v.val / p := congrArg (fun q => q.2.val) hp'
  apply Fin.ext
  rw [← Nat.div_add_mod u.val p, ← Nat.div_add_mod v.val p, h2, h1]

/-- Impossible `(G.order = 12, exp = 4)`: if `∀ y, 4•y = 0` and `ord x = 4`, then `8 ∣ G.order`. -/
private theorem exp4_gt4_eight_dvd (G : FinAbelianGroup) (hlt : 4 < G.order)
    (x : Fin G.order) (hx : ord G x = 4) (hexp : ∀ y : Fin G.order, nsmul G 4 y = G.zero) :
    8 ∣ G.order := by
  obtain ⟨y, hy_out⟩ := exists_not_in_img hlt (fun i : Fin 4 => nsmul G i.val x)
  by_cases h2y : ∃ i : Fin 4, nsmul G i.val x = G.add y y
  · obtain ⟨i, hi⟩ := h2y
    -- 2•y ∈ ⟨x⟩, so 2•y ∈ {0, 2•x}, giving a ∉ ⟨x⟩ of order 2 -> subgroup ⟨a, x⟩ of size 8!
    have h4 : nsmul G (2 * i.val) x = G.zero := by
      rw [nsmul_mul, hi]
      have h1 : nsmul G 2 (G.add y y) = nsmul G 4 y := by simp [nsmul, G.add_zero, G.add_assoc]
      rw [h1]; exact hexp y
    have hdvd : 4 ∣ 2 * i.val := by have h0 := ord_dvd_of_nsmul_zero G x h4; rw [hx] at h0; exact h0
    have hmod : (2 * i.val) % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hi02 : i.val = 0 ∨ i.val = 2 := by have := i.isLt; omega
    have ha_ex : ∃ a : Fin G.order, (∀ k : Fin 4, nsmul G k.val x ≠ a) ∧ G.add a a = G.zero := by
      rcases hi02 with h0 | h2
      · rw [h0] at hi; exact ⟨y, hy_out, hi.symm⟩
      · rw [h2] at hi
        refine ⟨G.add y x, ?_, ?_⟩
        · intro k hk
          have h1 : y = nsmul G ((k.val + 3) % 4) x := by
            have hx4 : nsmul G 4 x = G.zero := hx ▸ (ord_spec G x).2.1
            rw [nsmul_mod G 4 x hx4, nsmul_add]
            apply add_right_cancel G (z := x)
            rw [G.add_assoc, show G.add (nsmul G 3 x) x = nsmul G 4 x by rw [G.add_comm]; rfl,
                hx4, G.add_zero]; exact hk.symm
          exact hy_out ⟨(k.val + 3) % 4, Nat.mod_lt _ (by decide)⟩ h1.symm
        · rw [G.add_assoc, ← G.add_assoc x y x, G.add_comm x y, G.add_assoc y x x, ← G.add_assoc, ← hi]
          have h4x : G.add (nsmul G 2 x) (G.add x x) = nsmul G 4 x := by simp [nsmul, G.add_zero, G.add_assoc]
          rw [h4x, ← hx, (ord_spec G x).2.1]
    obtain ⟨a, ha_out, ha2⟩ := ha_ex
    have ha_ord : ord G a = 2 := by
      have hdvd' : ord G a ∣ 2 := ord_dvd_of_nsmul_zero G a (by simp [nsmul, G.add_zero, ha2])
      have hsp := ord_spec G a
      have hne1 : ord G a ≠ 1 := fun h1 => by
        have hz := hsp.2.1; rw [h1] at hz; simp [nsmul, G.add_zero] at hz; exact ha_out ⟨0, by decide⟩ hz.symm
      have hle := Nat.le_of_dvd (by decide) hdvd'
      omega
    have hinter : ∀ r s : Nat, r < 2 → s < 4 → nsmul G r a = nsmul G s x → r = 0 ∧ s = 0 := by
      intro r s hr hs heq
      have hr0 : r = 0 := by
        by_cases h0 : r = 0
        · exact h0
        · have hr1 : r = 1 := by omega
          subst hr1; simp [nsmul, G.add_zero] at heq; exact False.elim (ha_out ⟨s, hs⟩ heq.symm)
      subst hr0; simp only [nsmul] at heq
      exact ⟨rfl, (nsmul_inj_lt_ord G x (by omega) (by omega) (show nsmul G 0 x = nsmul G s x from heq)).symm⟩
    let H : Subgrp G := {
      mem := fun z => ∃ idx : Fin 8, G.add (nsmul G (idx.val % 2) a) (nsmul G (idx.val / 2) x) = z
      zero_mem := ⟨⟨0, by decide⟩, by simp [nsmul, G.zero_add]⟩
      add_mem := by
        rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
        refine ⟨⟨(u.val % 2 + v.val % 2) % 2 + 2 * ((u.val / 2 + v.val / 2) % 4), by omega⟩, ?_⟩
        have hm : ((u.val % 2 + v.val % 2) % 2 + 2 * ((u.val / 2 + v.val / 2) % 4)) % 2 = (u.val % 2 + v.val % 2) % 2 := by omega
        have hd : ((u.val % 2 + v.val % 2) % 2 + 2 * ((u.val / 2 + v.val / 2) % 4)) / 2 = (u.val / 2 + v.val / 2) % 4 := by omega
        rw [hm, hd, nsmul_mod G 2 a (ha_ord ▸ (ord_spec G a).2.1), nsmul_mod G 4 x (hx ▸ (ord_spec G x).2.1),
            nsmul_add, nsmul_add, G.add_assoc, ← G.add_assoc (nsmul G (v.val % 2) a),
            G.add_comm (nsmul G (v.val % 2) a), G.add_assoc (nsmul G (u.val / 2) x), ← G.add_assoc]
      neg_mem := by
        rintro _ ⟨u, rfl⟩
        refine ⟨⟨(2 - u.val % 2) % 2 + 2 * ((4 - u.val / 2) % 4), by omega⟩, ?_⟩
        have hm : ((2 - u.val % 2) % 2 + 2 * ((4 - u.val / 2) % 4)) % 2 = (2 - u.val % 2) % 2 := by omega
        have hd : ((2 - u.val % 2) % 2 + 2 * ((4 - u.val / 2) % 4)) / 2 = (4 - u.val / 2) % 4 := by omega
        rw [hm, hd, nsmul_mod G 2 a (ha_ord ▸ (ord_spec G a).2.1), nsmul_mod G 4 x (hx ▸ (ord_spec G x).2.1)]
        apply G.add_left_cancel (x := G.add (nsmul G (u.val % 2) a) (nsmul G (u.val / 2) x))
        rw [G.add_right_neg, G.add_assoc, ← G.add_assoc (nsmul G (u.val / 2) x),
            G.add_comm (nsmul G (u.val / 2) x), G.add_assoc (nsmul G (2 - u.val % 2) a),
            ← G.add_assoc, ← nsmul_add, ← nsmul_add]
        have hu := u.isLt
        rw [show u.val % 2 + (2 - u.val % 2) = 2 by omega, show u.val / 2 + (4 - u.val / 2) = 4 by omega,
            ← ha_ord, (ord_spec G a).2.1, ← hx, (ord_spec G x).2.1, G.zero_add]
    }
    have hinj := direct_sum2_inj G a x 2 4 ha_ord hx hinter
    refine lagrange_subgrp G H (fun idx => G.add (nsmul G (idx.val % 2) a) (nsmul G (idx.val / 2) x))
      (fun u v huv => ?_) (fun i => ⟨i, rfl⟩) (fun _ h => h)
    have hp := hinj (a₁ := (⟨u.val % 2, by omega⟩, ⟨u.val / 2, by have := u.isLt; omega⟩))
                    (a₂ := (⟨v.val % 2, by omega⟩, ⟨v.val / 2, by have := v.isLt; omega⟩)) huv
    apply Fin.ext
    have h1 : u.val % 2 = v.val % 2 := congrArg (fun p => p.1.val) hp
    have h2 : u.val / 2 = v.val / 2 := congrArg (fun p => p.2.val) hp
    omega
  · have h2y_out : ∀ i : Fin 4, nsmul G i.val x ≠ G.add y y := fun i hi => h2y ⟨i, hi⟩
    -- 2•y ∉ ⟨x⟩ -> ⟨x, y⟩ has size 16, hence 16 ∣ G.order, hence 8 ∣ G.order!
    have hy2_ne0 : G.add y y ≠ G.zero := fun h => h2y_out ⟨0, by decide⟩ h.symm
    have hy_ord : ord G y = 4 := by
      have hdvd : ord G y ∣ 4 := ord_dvd_of_nsmul_zero G y (hexp y)
      have hsp := ord_spec G y
      have hne1 : ord G y ≠ 1 := fun h1 => by
        have hz := hsp.2.1; rw [h1] at hz; simp [nsmul, G.add_zero] at hz
        rw [hz, G.zero_add] at hy2_ne0; exact hy2_ne0 rfl
      have hne2 : ord G y ≠ 2 := fun h2 => by
        have hz := hsp.2.1; rw [h2] at hz; simp [nsmul, G.add_zero] at hz; exact hy2_ne0 hz
      have hle : ord G y ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      have hmod : 4 % ord G y = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hfin4 : ∀ d : Fin 5, 1 ≤ d.val → 4 % d.val = 0 → d.val = 1 ∨ d.val = 2 ∨ d.val = 4 := by decide
      have h124 := hfin4 ⟨ord G y, by omega⟩ hsp.1 hmod
      change ord G y = 1 ∨ ord G y = 2 ∨ ord G y = 4 at h124; omega
    have hinter : ∀ r s : Nat, r < 4 → s < 4 → nsmul G r x = nsmul G s y → r = 0 ∧ s = 0 := by
      intro r s hr hs heq
      have hs0 : s = 0 := by
        by_cases h0 : s = 0
        · exact h0
        · exfalso
          have hs123 : s = 1 ∨ s = 2 ∨ s = 3 := by omega
          rcases hs123 with rfl | rfl | rfl
          · have h2 := congrArg (fun z => nsmul G 2 z) heq
            rw [← nsmul_mul, ← nsmul_mod G 4 x (hx ▸ (ord_spec G x).2.1)] at h2
            simp only [nsmul, G.add_zero] at h2
            exact h2y_out ⟨(2 * r) % 4, Nat.mod_lt _ (by decide)⟩ h2
          · simp only [nsmul, G.add_zero] at heq; exact h2y_out ⟨r, hr⟩ heq
          · have h2 := congrArg (fun z => nsmul G 2 z) heq
            rw [← nsmul_mul, ← nsmul_mul, ← nsmul_mod G 4 y (hexp y) (2 * 3),
                show 2 * 3 % 4 = 2 by decide, ← nsmul_mod G 4 x (hx ▸ (ord_spec G x).2.1)] at h2
            simp only [nsmul, G.add_zero] at h2
            exact h2y_out ⟨(2 * r) % 4, Nat.mod_lt _ (by decide)⟩ h2
      subst hs0; simp only [nsmul] at heq
      exact ⟨nsmul_inj_lt_ord G x (hx ▸ hr) (hx ▸ (by decide : 0 < 4)) heq, rfl⟩
    let H : Subgrp G := {
      mem := fun z => ∃ idx : Fin 16, G.add (nsmul G (idx.val % 4) x) (nsmul G (idx.val / 4) y) = z
      zero_mem := ⟨⟨0, by decide⟩, by simp [nsmul, G.zero_add]⟩
      add_mem := by
        rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
        refine ⟨⟨(u.val % 4 + v.val % 4) % 4 + 4 * ((u.val / 4 + v.val / 4) % 4), by omega⟩, ?_⟩
        have hm : ((u.val % 4 + v.val % 4) % 4 + 4 * ((u.val / 4 + v.val / 4) % 4)) % 4 = (u.val % 4 + v.val % 4) % 4 := by omega
        have hd : ((u.val % 4 + v.val % 4) % 4 + 4 * ((u.val / 4 + v.val / 4) % 4)) / 4 = (u.val / 4 + v.val / 4) % 4 := by omega
        rw [hm, hd, nsmul_mod G 4 x (hx ▸ (ord_spec G x).2.1), nsmul_mod G 4 y (hexp y),
            nsmul_add, nsmul_add, G.add_assoc, ← G.add_assoc (nsmul G (v.val % 4) x),
            G.add_comm (nsmul G (v.val % 4) x), G.add_assoc (nsmul G (u.val / 4) y), ← G.add_assoc]
      neg_mem := by
        rintro _ ⟨u, rfl⟩
        refine ⟨⟨(4 - u.val % 4) % 4 + 4 * ((4 - u.val / 4) % 4), by omega⟩, ?_⟩
        have hm : ((4 - u.val % 4) % 4 + 4 * ((4 - u.val / 4) % 4)) % 4 = (4 - u.val % 4) % 4 := by omega
        have hd : ((4 - u.val % 4) % 4 + 4 * ((4 - u.val / 4) % 4)) / 4 = (4 - u.val / 4) % 4 := by omega
        rw [hm, hd, nsmul_mod G 4 x (hx ▸ (ord_spec G x).2.1), nsmul_mod G 4 y (hexp y)]
        apply G.add_left_cancel (x := G.add (nsmul G (u.val % 4) x) (nsmul G (u.val / 4) y))
        rw [G.add_right_neg, G.add_assoc, ← G.add_assoc (nsmul G (u.val / 4) y),
            G.add_comm (nsmul G (u.val / 4) y), G.add_assoc (nsmul G (4 - u.val % 4) x),
            ← G.add_assoc, ← nsmul_add, ← nsmul_add]
        have hu := u.isLt
        have hx4 : nsmul G 4 x = G.zero := hx ▸ (ord_spec G x).2.1
        rw [show u.val % 4 + (4 - u.val % 4) = 4 by omega, show u.val / 4 + (4 - u.val / 4) = 4 by omega,
            hx4, hexp y, G.zero_add]
    }
    have hinj := direct_sum2_inj G x y 4 4 hx hy_ord hinter
    have h16 : 16 ∣ G.order := by
      refine lagrange_subgrp G H (fun idx => G.add (nsmul G (idx.val % 4) x) (nsmul G (idx.val / 4) y))
        (fun u v huv => ?_) (fun i => ⟨i, rfl⟩) (fun _ h => h)
      have hp := hinj (a₁ := (⟨u.val % 4, by omega⟩, ⟨u.val / 4, by have := u.isLt; omega⟩))
                      (a₂ := (⟨v.val % 4, by omega⟩, ⟨v.val / 4, by have := v.isLt; omega⟩)) huv
      apply Fin.ext
      have h1 : u.val % 4 = v.val % 4 := congrArg (fun p => p.1.val) hp
      have h2 : u.val / 4 = v.val / 4 := congrArg (fun p => p.2.val) hp
      omega
    obtain ⟨k, hk⟩ := h16
    exact ⟨2 * k, by omega⟩

end SmallClassify

/-- Complete classification of every finite abelian group `G` of order `5 ≤ G.order ≤ 16`:
    either `G` has exponent 2 (`∀ y, G.add y y = G.zero`), or `G` is isomorphic to one of the
    18 canonical `SmallModel` groups. -/
theorem classify_small_abelian (G : FinAbelianGroup) (h5 : 5 ≤ G.order) (h16 : G.order ≤ 16) :
    (∀ y : Fin G.order, G.add y y = G.zero) ∨ ∃ M : SmallModel, Nonempty (ModelIso M G) := by
  obtain ⟨x, hmax⟩ := SmallClassify.max_order_elem G
  have hx_dvd : SmallClassify.ord G x ∣ G.order := SmallClassify.ord_dvd_order G x
  have hord_dvd := SmallClassify.ord_dvd_max_small G h16 x hmax
  have hexp : ∀ y : Fin G.order, SmallClassify.nsmul G (SmallClassify.ord G x) y = G.zero := by
    intro y
    obtain ⟨q, hq⟩ := hord_dvd y
    rw [hq, Nat.mul_comm, SmallClassify.nsmul_mul, (SmallClassify.ord_spec G y).2.1, SmallClassify.nsmul_zero_elem]
  have hx_ne1 : SmallClassify.ord G x ≠ 1 := by
    intro h1
    have h0 : ∀ y : Fin G.order, y = G.zero := fun y => by
      have hz := hexp y; rw [h1] at hz; simpa [SmallClassify.nsmul, G.add_zero] using hz
    have hlt : 1 < G.order := by omega
    obtain ⟨y, hy⟩ := SmallClassify.exists_not_in_img hlt (fun _ : Fin 1 => G.zero)
    exact hy ⟨0, by decide⟩ (h0 y).symm
  by_cases he2 : SmallClassify.ord G x = 2
  · left
    intro y
    have hz := hexp y; rw [he2] at hz; simpa [SmallClassify.nsmul, G.add_zero] using hz
  · right
    have hx_pos := (SmallClassify.ord_spec G x).1
    have hx_le : SmallClassify.ord G x ≤ G.order := Nat.le_of_dvd G.order_pos hx_dvd
    have hx_mod : G.order % SmallClassify.ord G x = 0 := Nat.mod_eq_zero_of_dvd hx_dvd
    have hge3 : 3 ≤ SmallClassify.ord G x := by omega
    have hw_cases : G.order = 5 ∨ G.order = 6 ∨ G.order = 7 ∨ G.order = 8 ∨ G.order = 9 ∨ G.order = 10 ∨
        G.order = 11 ∨ G.order = 12 ∨ G.order = 13 ∨ G.order = 14 ∨ G.order = 15 ∨ G.order = 16 := by omega
    rcases hw_cases with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
    · have hfin : ∀ d : Fin 17, 3 ≤ d.val → 5 % d.val = 0 → d.val = 5 := by decide
      have he : SmallClassify.ord G x = 5 := hfin ⟨SmallClassify.ord G x, by omega⟩ hge3 (hw ▸ hx_mod)
      exact ⟨.z5, SmallClassify.mkCyclicIso .z5 G x he hw (fun _ _ => rfl)⟩
    · have hfin : ∀ d : Fin 17, 3 ≤ d.val → 6 % d.val = 0 → d.val = 3 ∨ d.val = 6 := by decide
      rcases hfin ⟨SmallClassify.ord G x, by omega⟩ hge3 (hw ▸ hx_mod) with h3 | h6
      · exfalso
        have h9 := SmallClassify.prime_exp_sq_dvd G 3 (Or.inl rfl) (by omega) x h3 (h3 ▸ hexp)
        obtain ⟨k, hk⟩ := h9; omega
      · exact ⟨.z6, SmallClassify.mkCyclicIso .z6 G x h6 hw (fun _ _ => rfl)⟩
    · have hfin : ∀ d : Fin 17, 3 ≤ d.val → 7 % d.val = 0 → d.val = 7 := by decide
      have he : SmallClassify.ord G x = 7 := hfin ⟨SmallClassify.ord G x, by omega⟩ hge3 (hw ▸ hx_mod)
      exact ⟨.z7, SmallClassify.mkCyclicIso .z7 G x he hw (fun _ _ => rfl)⟩
    · have hfin : ∀ d : Fin 17, 3 ≤ d.val → 8 % d.val = 0 → d.val = 4 ∨ d.val = 8 := by decide
      rcases hfin ⟨SmallClassify.ord G x, by omega⟩ hge3 (hw ▸ hx_mod) with h4 | h8
      · exact ⟨.c2c4, SmallClassify.split_index_two .c2c4 4 G (by decide) rfl hw (fun _ _ => rfl) x h4 (h4 ▸ hexp) (Or.inl rfl)⟩
      · exact ⟨.z8, SmallClassify.mkCyclicIso .z8 G x h8 hw (fun _ _ => rfl)⟩
    · have hfin : ∀ d : Fin 17, 3 ≤ d.val → 9 % d.val = 0 → d.val = 3 ∨ d.val = 9 := by decide
      rcases hfin ⟨SmallClassify.ord G x, by omega⟩ hge3 (hw ▸ hx_mod) with h3 | h9
      · exact ⟨.c3c3, SmallClassify.split_c3c3 G hw x h3 (h3 ▸ hexp)⟩
      · exact ⟨.z9, SmallClassify.mkCyclicIso .z9 G x h9 hw (fun _ _ => rfl)⟩
    · have hfin : ∀ d : Fin 17, 3 ≤ d.val → 10 % d.val = 0 → d.val = 5 ∨ d.val = 10 := by decide
      rcases hfin ⟨SmallClassify.ord G x, by omega⟩ hge3 (hw ▸ hx_mod) with h5' | h10
      · exfalso
        have h25 := SmallClassify.prime_exp_sq_dvd G 5 (Or.inr (Or.inl rfl)) (by omega) x h5' (h5' ▸ hexp)
        obtain ⟨k, hk⟩ := h25; omega
      · exact ⟨.z10, SmallClassify.mkCyclicIso .z10 G x h10 hw (fun _ _ => rfl)⟩
    · have hfin : ∀ d : Fin 17, 3 ≤ d.val → 11 % d.val = 0 → d.val = 11 := by decide
      have he : SmallClassify.ord G x = 11 := hfin ⟨SmallClassify.ord G x, by omega⟩ hge3 (hw ▸ hx_mod)
      exact ⟨.z11, SmallClassify.mkCyclicIso .z11 G x he hw (fun _ _ => rfl)⟩
    · have hfin : ∀ d : Fin 17, 3 ≤ d.val → 12 % d.val = 0 → d.val = 3 ∨ d.val = 4 ∨ d.val = 6 ∨ d.val = 12 := by decide
      rcases hfin ⟨SmallClassify.ord G x, by omega⟩ hge3 (hw ▸ hx_mod) with h3 | h4 | h6 | h12
      · exfalso
        have h9 := SmallClassify.prime_exp_sq_dvd G 3 (Or.inl rfl) (by omega) x h3 (h3 ▸ hexp)
        obtain ⟨k, hk⟩ := h9; omega
      · exfalso
        have h8 := SmallClassify.exp4_gt4_eight_dvd G (by omega) x h4 (h4 ▸ hexp)
        obtain ⟨k, hk⟩ := h8; omega
      · exact ⟨.c2c6, SmallClassify.split_index_two .c2c6 6 G (by decide) rfl hw (fun _ _ => rfl) x h6 (h6 ▸ hexp) (Or.inr (Or.inl rfl))⟩
      · exact ⟨.z12, SmallClassify.mkCyclicIso .z12 G x h12 hw (fun _ _ => rfl)⟩
    · have hfin : ∀ d : Fin 17, 3 ≤ d.val → 13 % d.val = 0 → d.val = 13 := by decide
      have he : SmallClassify.ord G x = 13 := hfin ⟨SmallClassify.ord G x, by omega⟩ hge3 (hw ▸ hx_mod)
      exact ⟨.z13, SmallClassify.mkCyclicIso .z13 G x he hw (fun _ _ => rfl)⟩
    · have hfin : ∀ d : Fin 17, 3 ≤ d.val → 14 % d.val = 0 → d.val = 7 ∨ d.val = 14 := by decide
      rcases hfin ⟨SmallClassify.ord G x, by omega⟩ hge3 (hw ▸ hx_mod) with h7 | h14
      · exfalso
        have h49 := SmallClassify.prime_exp_sq_dvd G 7 (Or.inr (Or.inr rfl)) (by omega) x h7 (h7 ▸ hexp)
        obtain ⟨k, hk⟩ := h49; omega
      · exact ⟨.z14, SmallClassify.mkCyclicIso .z14 G x h14 hw (fun _ _ => rfl)⟩
    · have hfin : ∀ d : Fin 17, 3 ≤ d.val → 15 % d.val = 0 → d.val = 3 ∨ d.val = 5 ∨ d.val = 15 := by decide
      rcases hfin ⟨SmallClassify.ord G x, by omega⟩ hge3 (hw ▸ hx_mod) with h3 | h5' | h15
      · exfalso
        have h9 := SmallClassify.prime_exp_sq_dvd G 3 (Or.inl rfl) (by omega) x h3 (h3 ▸ hexp)
        obtain ⟨k, hk⟩ := h9; omega
      · exfalso
        have h25 := SmallClassify.prime_exp_sq_dvd G 5 (Or.inr (Or.inl rfl)) (by omega) x h5' (h5' ▸ hexp)
        obtain ⟨k, hk⟩ := h25; omega
      · exact ⟨.z15, SmallClassify.mkCyclicIso .z15 G x h15 hw (fun _ _ => rfl)⟩
    · have hfin : ∀ d : Fin 17, 3 ≤ d.val → 16 % d.val = 0 → d.val = 4 ∨ d.val = 8 ∨ d.val = 16 := by decide
      rcases hfin ⟨SmallClassify.ord G x, by omega⟩ hge3 (hw ▸ hx_mod) with h4 | h8 | h16'
      · rcases SmallClassify.split_order16_exp4 G hw x h4 (h4 ▸ hexp) with h1 | h2
        · exact ⟨.c2c2c4, h1⟩
        · exact ⟨.c4c4, h2⟩
      · exact ⟨.c2c8, SmallClassify.split_index_two .c2c8 8 G (by decide) rfl hw (fun _ _ => rfl) x h8 (h8 ▸ hexp) (Or.inr (Or.inr rfl))⟩
      · exact ⟨.z16, SmallClassify.mkCyclicIso .z16 G x h16' hw (fun _ _ => rfl)⟩

end AlspachSixReg

