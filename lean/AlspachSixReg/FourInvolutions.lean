import AlspachSixReg.SpecGate
import AlspachSixReg.Reflection
import AlspachSixReg.MirrorExtension
import AlspachSixReg.FourInvOrbits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace AlspachSixReg

namespace FourInv

private def xorFin {w : Nat} (hpow : w = 8 ∨ w = 16) (x y : Fin w) : Fin w :=
  ⟨x.val ^^^ y.val, by
    rcases hpow with rfl | rfl
    · exact Nat.xor_lt_two_pow (n := 3) (by omega) (by omega)
    · exact Nat.xor_lt_two_pow (n := 4) (by omega) (by omega)⟩

private def nsmul (A : FinAbelianGroup) : Nat → Fin A.order → Fin A.order
  | 0, _ => A.zero
  | k + 1, a => A.add a (nsmul A k a)

private theorem nsmul_add (A : FinAbelianGroup) (m n : Nat) (a : Fin A.order) :
    nsmul A (m + n) a = A.add (nsmul A m a) (nsmul A n a) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, nsmul, A.zero_add]
  | succ k ih =>
    rw [Nat.succ_add, nsmul, ih, nsmul, A.add_assoc]

private theorem add_right_cancel (A : FinAbelianGroup) {x y z : Fin A.order}
    (h : A.add x z = A.add y z) : x = y := by
  rw [A.add_comm x z, A.add_comm y z] at h
  exact A.add_left_cancel h

private theorem neg_eq_self_of_add_self (A : FinAbelianGroup) {x : Fin A.order}
    (h : A.add x x = A.zero) : A.neg x = x := by
  have h1 : A.add x (A.neg x) = A.add x x := (A.add_right_neg x).trans h.symm
  exact A.add_left_cancel h1

private theorem add_neg_cancel_right (A : FinAbelianGroup) (x y : Fin A.order) :
    A.add (A.add x y) (A.neg y) = x := by
  rw [A.add_assoc, A.add_right_neg, A.add_zero]

private theorem pigeonhole_fin {N : Nat} (f : Nat → Fin N) :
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
      · have hlt_all : ∀ t : Nat, t ≤ k → (f (if t < i₀ then t else t + 1)).val < k := by
          intro t ht
          have hidx_le : (if t < i₀ then t else t + 1) ≤ k + 1 := by split <;> omega
          have hidx_ne : (if t < i₀ then t else t + 1) ≠ i₀ := by split <;> omega
          have hne_k : (f (if t < i₀ then t else t + 1)).val ≠ k := fun heq =>
            hhit2 ⟨_, hidx_le, hidx_ne, heq⟩
          have hlt' := (f (if t < i₀ then t else t + 1)).isLt
          omega
        by_cases hk0 : k = 0
        · subst hk0
          have h0 : (f 0).val = 0 := by have := (f 0).isLt; omega
          have h1 : (f 1).val = 0 := by have := (f 1).isLt; omega
          exact ⟨0, 1, by omega, by omega, Fin.ext (h0.trans h1.symm)⟩
        · have hkpos : 0 < k := by omega
          let g' : Nat → Fin k := fun t =>
            if h : t ≤ k then ⟨(f (if t < i₀ then t else t + 1)).val, hlt_all t h⟩
            else ⟨0, hkpos⟩
          obtain ⟨a, b, hab, hb, hgab⟩ := ih g'
          have ha : a ≤ k := by omega
          have hval : (g' a).val = (g' b).val := congrArg Fin.val hgab
          simp only [g', dite_eq_left ha, dite_eq_left hb] at hval
          let ia := if a < i₀ then a else a + 1
          let ib := if b < i₀ then b else b + 1
          have hia_ib : ia < ib := by dsimp only [ia, ib]; split <;> split <;> omega
          have hib_le : ib ≤ k + 1 := by dsimp only [ib]; split <;> omega
          exact ⟨ia, ib, hia_ib, hib_le, Fin.ext hval⟩
    · by_cases hk0 : k = 0
      · subst hk0
        exact False.elim (hhit ⟨0, by omega, by have := (f 0).isLt; omega⟩)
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

private theorem least_pos_nat (P : Nat → Prop) (hex : ∃ m : Nat, 0 < m ∧ P m) :
    ∃ m : Nat, 0 < m ∧ P m ∧ ∀ k : Nat, 0 < k → k < m → ¬ P k := by
  classical
  obtain ⟨m, hmpos, hmP⟩ := hex
  have go : ∀ n : Nat, (∃ k : Nat, 0 < k ∧ k ≤ n ∧ P k) →
      ∃ m : Nat, 0 < m ∧ P m ∧ ∀ j : Nat, 0 < j → j < m → ¬ P j := by
    intro n
    induction n with
    | zero =>
      rintro ⟨k, hk1, hk2, _⟩; omega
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

private theorem lift_from_xor_fibre
    {A : FinAbelianGroup} {S : SixRegCayley A}
    {w : Nat} (hw : 0 < w) (hpow : w = 8 ∨ w = 16) (U : List Nat)
    (hU_lt : ∀ d ∈ U, d < w)
    (a : Fin A.order) (ha_ni : ¬ A.IsInvolution a)
    (φ : Fin w → Fin A.order)
    (hφ_inj : ∀ x y, φ x = φ y → x = y)
    (hφ_zero : φ ⟨0, hw⟩ = A.zero)
    (hφ_xor : ∀ x y : Fin w, φ (xorFin hpow x y) = A.add (φ x) (φ y))
    (hgen_in : ∀ r : Fin 6, S.gens r = a ∨ S.gens r = A.neg a ∨
      ∃ d ∈ U, ∃ hd : d < w, S.gens r = φ ⟨d, hd⟩)
    (hgen_a : ∃ r : Fin 6, S.gens r = a)
    (hgen_na : ∃ r : Fin 6, S.gens r = A.neg a)
    (hgen_U : ∀ d ∈ U, ∀ hd : d < w, ∃ r : Fin 6, S.gens r = φ ⟨d, hd⟩)
    (hmodel : ∀ (t : Fin w) (m : Nat), (if t.val = 0 then 3 ≤ m else 2 ≤ m) →
      HasSimpleThreeDecomp (m * w) (layeredAdj m w hw (xorFourAdj w U) (xorTwist w t.val t.isLt hpow))) :
    HasThreeHamiltonDecomp A S := by
  have hφ_self : ∀ x : Fin w, A.add (φ x) (φ x) = A.zero := by
    intro x
    have h1 := hφ_xor x x
    have h2 : xorFin hpow x x = ⟨0, hw⟩ := by
      apply Fin.ext; simp [xorFin, Nat.xor_self]
    rw [h2, hφ_zero] at h1
    exact h1.symm
  have hφ_neg : ∀ x : Fin w, A.neg (φ x) = φ x := fun x =>
    neg_eq_self_of_add_self A (hφ_self x)
  have hex_m : ∃ m : Nat, 0 < m ∧ ∃ t : Fin w, φ t = nsmul A m a := by
    obtain ⟨i, j, hij, _, heq⟩ := pigeonhole_fin (fun k => nsmul A k a)
    refine ⟨j - i, by omega, ⟨0, hw⟩, ?_⟩
    rw [hφ_zero]
    have hsum : nsmul A j a = A.add (nsmul A i a) (nsmul A (j - i) a) := by
      rw [← nsmul_add, show i + (j - i) = j by omega]
    rw [← heq] at hsum
    have h0 : A.add (nsmul A i a) A.zero = A.add (nsmul A i a) (nsmul A (j - i) a) := by
      rw [A.add_zero]; exact hsum
    exact A.add_left_cancel h0
  obtain ⟨m, hmpos, ⟨t, ht_eq⟩, hmin⟩ := least_pos_nat (fun k => ∃ y : Fin w, φ y = nsmul A k a) hex_m
  have hm_ge2 : 2 ≤ m := by
    by_cases hm1 : m = 1
    · subst hm1
      have ha_eq : a = φ t := by
        have h1 : nsmul A 1 a = a := by simp only [nsmul, A.add_zero]
        rw [h1] at ht_eq; exact ht_eq.symm
      have ha_ne0 : a ≠ A.zero := by
        obtain ⟨r, hr⟩ := hgen_a
        rw [← hr]; exact S.gens_ne_zero r
      have ha_inv : A.IsInvolution a := ⟨ha_ne0, by rw [ha_eq]; exact hφ_self t⟩
      exact False.elim (ha_ni ha_inv)
    · omega
  have hm_cond : if t.val = 0 then 3 ≤ m else 2 ≤ m := by
    split
    · rename_i ht0
      by_cases hm2 : m = 2
      · subst hm2
        have ht_fin : t = ⟨0, hw⟩ := Fin.ext ht0
        have h2a : A.add a a = A.zero := by
          have h1 : nsmul A 2 a = A.add a a := by simp only [nsmul, A.add_zero]
          rw [ht_fin, hφ_zero, h1] at ht_eq
          exact ht_eq.symm
        have ha_ne0 : a ≠ A.zero := by
          obtain ⟨r, hr⟩ := hgen_a
          rw [← hr]; exact S.gens_ne_zero r
        exact False.elim (ha_ni ⟨ha_ne0, h2a⟩)
      · omega
    · exact hm_ge2
  let F : Fin (m * w) → Fin A.order := fun u =>
    A.add (nsmul A (Mirror.pos hw u).1 a) (φ (Mirror.pos hw u).2)
  have hF_pack : ∀ (l : Nat) (hl : l < m) (x : Fin w),
      F (Mirror.pack l hl x) = A.add (nsmul A l a) (φ x) := by
    intro l hl x
    dsimp only [F]
    rw [Mirror.pos_pack]
  have hF_inj : ∀ u v : Fin (m * w), F u = F v → u = v := by
    intro u v huv
    let lu := (Mirror.pos hw u).1
    let xu := (Mirror.pos hw u).2
    let lv := (Mirror.pos hw v).1
    let xv := (Mirror.pos hw v).2
    have hlu : lu < m := (Nat.div_lt_iff_lt_mul hw).mpr u.isLt
    have hlv : lv < m := (Nat.div_lt_iff_lt_mul hw).mpr v.isLt
    have hsame_l : lu = lv := by
      by_cases hle : lu ≤ lv
      · by_cases heq : lu = lv
        · exact heq
        · exfalso
          apply hmin (lv - lu) (by omega) (by omega)
          refine ⟨xorFin hpow xu xv, ?_⟩
          rw [hφ_xor]
          have h1 : A.add (nsmul A lu a) (φ xu) = A.add (nsmul A lv a) (φ xv) := huv
          have h2 : nsmul A lv a = A.add (nsmul A lu a) (nsmul A (lv - lu) a) := by
            rw [← nsmul_add, show lu + (lv - lu) = lv by omega]
          rw [h2, A.add_assoc] at h1
          have h3 : φ xu = A.add (nsmul A (lv - lu) a) (φ xv) := A.add_left_cancel h1
          rw [h3, A.add_assoc, hφ_self xv, A.add_zero]
      · exfalso
        apply hmin (lu - lv) (by omega) (by omega)
        refine ⟨xorFin hpow xv xu, ?_⟩
        rw [hφ_xor]
        have h1 : A.add (nsmul A lv a) (φ xv) = A.add (nsmul A lu a) (φ xu) := huv.symm
        have h2 : nsmul A lu a = A.add (nsmul A lv a) (nsmul A (lu - lv) a) := by
          rw [← nsmul_add, show lv + (lu - lv) = lu by omega]
        rw [h2, A.add_assoc] at h1
        have h3 : φ xv = A.add (nsmul A (lu - lv) a) (φ xu) := A.add_left_cancel h1
        rw [h3, A.add_assoc, hφ_self xu, A.add_zero]
    have hxu_xv : xu = xv := by
      have h1 : A.add (nsmul A lu a) (φ xu) = A.add (nsmul A lv a) (φ xv) := huv
      rw [hsame_l] at h1
      exact hφ_inj _ _ (A.add_left_cancel h1)
    exact Mirror.pos_inj hw (Prod.ext hsame_l hxu_xv)
  have htwist_eq : ∀ x : Fin w, xorTwist w t.val t.isLt hpow x = xorFin hpow x t := by
    intro x; apply Fin.ext; rfl
  have hstep_pos : ∀ u : Fin (m * w),
      ∃ v : Fin (m * w), F v = A.add (F u) a ∧
        (Mirror.Straight (Mirror.pos hw u) (Mirror.pos hw v) ∨
         Mirror.Wrap m (xorTwist w t.val t.isLt hpow) (Mirror.pos hw u) (Mirror.pos hw v)) := by
    intro u
    let l := (Mirror.pos hw u).1
    let x := (Mirror.pos hw u).2
    have hl : l < m := (Nat.div_lt_iff_lt_mul hw).mpr u.isLt
    by_cases hlt : l + 1 < m
    · refine ⟨Mirror.pack (l + 1) hlt x, ?_, Or.inl ?_⟩
      · rw [hF_pack]
        change A.add (A.add a (nsmul A l a)) (φ x) = A.add (A.add (nsmul A l a) (φ x)) a
        rw [A.add_comm a (nsmul A l a), A.add_assoc, A.add_comm a (φ x), ← A.add_assoc]
      · rw [Mirror.pos_pack]; exact ⟨rfl, rfl⟩
    · have hlm : l + 1 = m := by omega
      refine ⟨Mirror.pack 0 (by omega) (xorTwist w t.val t.isLt hpow x), ?_, Or.inr ?_⟩
      · rw [hF_pack, htwist_eq]
        change A.add A.zero (φ (xorFin hpow x t)) = A.add (A.add (nsmul A l a) (φ x)) a
        rw [A.zero_add, hφ_xor, ht_eq]
        have hm_eq : nsmul A m a = A.add a (nsmul A l a) := by
          rw [← hlm]; rfl
        rw [hm_eq, A.add_comm (φ x) (A.add a (nsmul A l a)), A.add_comm a (nsmul A l a),
            A.add_assoc, A.add_comm a (φ x), ← A.add_assoc]
      · rw [Mirror.pos_pack]; exact ⟨hlm, rfl, rfl⟩
  have hstep_neg : ∀ u : Fin (m * w),
      ∃ v : Fin (m * w), F v = A.add (F u) (A.neg a) ∧
        (Mirror.Straight (Mirror.pos hw v) (Mirror.pos hw u) ∨
         Mirror.Wrap m (xorTwist w t.val t.isLt hpow) (Mirror.pos hw v) (Mirror.pos hw u)) := by
    intro u
    let l := (Mirror.pos hw u).1
    let x := (Mirror.pos hw u).2
    have hl : l < m := (Nat.div_lt_iff_lt_mul hw).mpr u.isLt
    by_cases hl0 : l = 0
    · refine ⟨Mirror.pack (m - 1) (by omega) (xorTwist w t.val t.isLt hpow x), ?_, Or.inr ?_⟩
      · rw [hF_pack, htwist_eq]
        have hstep1 : A.add (nsmul A (m - 1) a) (φ (xorFin hpow x t)) =
            A.add (A.add (nsmul A (m - 1) a) (φ t)) (φ x) := by
          rw [hφ_xor, A.add_comm (φ x) (φ t), ← A.add_assoc]
        have hstep2 : A.add (nsmul A (m - 1) a) (φ t) = A.neg a := by
          have hm1 : A.add a (nsmul A (m - 1) a) = φ t := by
            have hm_eq : m = (m - 1) + 1 := by omega
            have h1 : nsmul A m a = A.add a (nsmul A (m - 1) a) := by rw [hm_eq]; rfl
            rw [ht_eq, h1]
          rw [← hφ_neg t, ← hm1]
          apply add_right_cancel A (z := a)
          rw [A.add_assoc, A.add_comm (A.neg (A.add a (nsmul A (m - 1) a))) a,
              ← A.add_assoc, A.add_comm (nsmul A (m - 1) a) a, A.add_right_neg,
              A.add_comm (A.neg a) a, A.add_right_neg]
        rw [hstep1, hstep2]
        change A.add (A.neg a) (φ x) = A.add (A.add (nsmul A l a) (φ x)) (A.neg a)
        rw [hl0, nsmul, A.zero_add, A.add_comm]
      · rw [Mirror.pos_pack]
        refine ⟨by omega, hl0, ?_⟩
        apply Fin.ext
        change (x.val ^^^ t.val) ^^^ t.val = x.val
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · refine ⟨Mirror.pack (l - 1) (by omega) x, ?_, Or.inl ?_⟩
      · rw [hF_pack]
        have hl1 : nsmul A l a = A.add a (nsmul A (l - 1) a) := by
          have hl_eq : l = (l - 1) + 1 := by omega
          rw [hl_eq]; rfl
        change A.add (nsmul A (l - 1) a) (φ x) = A.add (A.add (nsmul A l a) (φ x)) (A.neg a)
        rw [hl1, A.add_assoc a (nsmul A (l - 1) a) (φ x), A.add_comm a (A.add (nsmul A (l - 1) a) (φ x)), add_neg_cancel_right]
      · rw [Mirror.pos_pack]; exact ⟨by omega, rfl⟩
  have hstep_hor : ∀ (u : Fin (m * w)) (d : Nat) (hdU : d ∈ U) (hd : d < w),
      ∃ v : Fin (m * w), F v = A.add (F u) (φ ⟨d, hd⟩) ∧
        ((Mirror.pos hw u).1 = (Mirror.pos hw v).1 ∧
          xorFourAdj w U (Mirror.pos hw u).2 (Mirror.pos hw v).2) := by
    intro u d hdU hd
    let l := (Mirror.pos hw u).1
    let x := (Mirror.pos hw u).2
    have hl : l < m := (Nat.div_lt_iff_lt_mul hw).mpr u.isLt
    let y : Fin w := xorFin hpow x ⟨d, hd⟩
    refine ⟨Mirror.pack l hl y, ?_, ?_⟩
    · rw [hF_pack]
      have hy : φ y = A.add (φ x) (φ ⟨d, hd⟩) := hφ_xor x ⟨d, hd⟩
      rw [hy, ← A.add_assoc]
    · rw [Mirror.pos_pack]
      exact ⟨rfl, ⟨d, hdU, rfl⟩⟩
  have hF_surj : ∀ y : Fin A.order, ∃ u : Fin (m * w), F u = y := by
    intro y
    have hreach := S.connected A.zero y
    have h0 : ∃ u : Fin (m * w), F u = A.zero :=
      ⟨Mirror.pack 0 (by omega) ⟨0, hw⟩, by rw [hF_pack, nsmul, hφ_zero, A.zero_add]⟩
    suffices ∀ z : Fin A.order, CayleyReach A S.gens A.zero z → ∃ u : Fin (m * w), F u = z from
      this y hreach
    intro z hz
    induction hz with
    | refl => exact h0
    | step _ hadj ih =>
      obtain ⟨u, rfl⟩ := ih
      obtain ⟨r, hr⟩ := hadj
      rw [← hr]
      rcases hgen_in r with h | h | ⟨d, hdU, hd, h⟩
      · rw [h]; obtain ⟨v, hv, _⟩ := hstep_pos u; exact ⟨v, hv⟩
      · rw [h]; obtain ⟨v, hv, _⟩ := hstep_neg u; exact ⟨v, hv⟩
      · rw [h]; obtain ⟨v, hv, _⟩ := hstep_hor u d hdU hd; exact ⟨v, hv⟩
  have hF_bij : IsBijective F := ⟨hF_inj, hF_surj⟩
  have hadj : ∀ u v : Fin (m * w),
      layeredAdj m w hw (xorFourAdj w U) (xorTwist w t.val t.isLt hpow) u v ↔
      CayleyAdj A S.gens (F u) (F v) := by
    intro u v
    constructor
    · intro h
      rcases h with ⟨hl, hd | hd⟩ | hs | hs | hw1 | hw2
      · obtain ⟨d, hdU, hxd⟩ := hd
        have hdlt : d < w := hU_lt d hdU
        obtain ⟨r, hr⟩ := hgen_U d hdU hdlt
        refine ⟨r, ?_⟩
        rw [hr]
        have hu_l : (Mirror.pos hw u).1 < m := (Nat.div_lt_iff_lt_mul hw).mpr u.isLt
        have hv_pack : v = Mirror.pack (Mirror.pos hw u).1 hu_l
            (xorFin hpow (Mirror.pos hw u).2 ⟨d, hdlt⟩) := by
          apply Mirror.pos_inj hw
          rw [Mirror.pos_pack hw (Mirror.pos hw u).1 hu_l]
          exact Prod.ext hl.symm (Fin.ext hxd.symm)
        have hpack_eq : F (Mirror.pack (Mirror.pos hw u).1 hu_l
            (xorFin hpow (Mirror.pos hw u).2 ⟨d, hdlt⟩)) = A.add (F u) (φ ⟨d, hdlt⟩) := by
          rw [hF_pack (Mirror.pos hw u).1 hu_l, hφ_xor, ← A.add_assoc]
        exact ((congrArg F hv_pack).trans hpack_eq).symm
      · obtain ⟨d, hdU, hxd⟩ := hd
        have hdlt : d < w := hU_lt d hdU
        obtain ⟨r, hr⟩ := hgen_U d hdU hdlt
        refine ⟨r, ?_⟩
        rw [hr]
        have hxd_sym : (Mirror.pos hw u).2.val ^^^ d = (Mirror.pos hw v).2.val := by
          rw [← hxd, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        have hu_l : (Mirror.pos hw u).1 < m := (Nat.div_lt_iff_lt_mul hw).mpr u.isLt
        have hv_pack : v = Mirror.pack (Mirror.pos hw u).1 hu_l
            (xorFin hpow (Mirror.pos hw u).2 ⟨d, hdlt⟩) := by
          apply Mirror.pos_inj hw
          rw [Mirror.pos_pack hw (Mirror.pos hw u).1 hu_l]
          exact Prod.ext hl.symm (Fin.ext hxd_sym.symm)
        have hpack_eq : F (Mirror.pack (Mirror.pos hw u).1 hu_l
            (xorFin hpow (Mirror.pos hw u).2 ⟨d, hdlt⟩)) = A.add (F u) (φ ⟨d, hdlt⟩) := by
          rw [hF_pack (Mirror.pos hw u).1 hu_l, hφ_xor, ← A.add_assoc]
        exact ((congrArg F hv_pack).trans hpack_eq).symm
      · obtain ⟨r, hr⟩ := hgen_a
        refine ⟨r, ?_⟩
        rw [hr]
        obtain ⟨v', hv', hdir⟩ := hstep_pos u
        have heqv : v' = v := by
          apply Mirror.pos_inj hw
          rcases hdir with hs' | hw'
          · exact Prod.ext (hs'.1.symm.trans hs.1) (hs'.2.symm.trans hs.2)
          · have hlt : (Mirror.pos hw v).1 < m := (Nat.div_lt_iff_lt_mul hw).mpr v.isLt
            omega
        rw [← heqv]; exact hv'.symm
      · obtain ⟨r, hr⟩ := hgen_na
        refine ⟨r, ?_⟩
        rw [hr]
        obtain ⟨v', hv', hdir⟩ := hstep_neg u
        have heqv : v' = v := by
          apply Mirror.pos_inj hw
          rcases hdir with hs' | hw'
          · exact Prod.ext (by omega) (hs'.2.trans hs.2.symm)
          · have hlt : (Mirror.pos hw v).1 < m := (Nat.div_lt_iff_lt_mul hw).mpr v.isLt
            omega
        rw [← heqv]; exact hv'.symm
      · obtain ⟨r, hr⟩ := hgen_a
        refine ⟨r, ?_⟩
        rw [hr]
        obtain ⟨v', hv', hdir⟩ := hstep_pos u
        have heqv : v' = v := by
          apply Mirror.pos_inj hw
          rcases hdir with hs' | hw'
          · have hlt : (Mirror.pos hw v').1 < m := (Nat.div_lt_iff_lt_mul hw).mpr v'.isLt
            omega
          · exact Prod.ext (hw'.2.1.trans hw1.2.1.symm) (hw'.2.2.symm.trans hw1.2.2)
        rw [← heqv]; exact hv'.symm
      · obtain ⟨r, hr⟩ := hgen_na
        refine ⟨r, ?_⟩
        rw [hr]
        obtain ⟨v', hv', hdir⟩ := hstep_neg u
        have heqv : v' = v := by
          apply Mirror.pos_inj hw
          rcases hdir with hs' | hw'
          · omega
          · refine Prod.ext (by omega) ?_
            have hx : xorTwist w t.val t.isLt hpow (Mirror.pos hw v').2 =
                xorTwist w t.val t.isLt hpow (Mirror.pos hw v).2 :=
              hw'.2.2.trans hw2.2.2.symm
            apply Fin.ext
            have hvx := congrArg Fin.val hx
            change (Mirror.pos hw v').2.val ^^^ t.val = (Mirror.pos hw v).2.val ^^^ t.val at hvx
            have hxor := congrArg (fun z => z ^^^ t.val) hvx
            simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using hxor
        rw [← heqv]; exact hv'.symm
    · rintro ⟨r, hr⟩
      rcases hgen_in r with h | h | ⟨d, hdU, hd, h⟩
      · rw [h] at hr
        obtain ⟨v', hv', hdir⟩ := hstep_pos u
        have heqv : v' = v := hF_inj _ _ (hv'.trans hr)
        subst heqv
        rcases hdir with hs | hw'
        · exact Or.inr (Or.inl hs)
        · exact Or.inr (Or.inr (Or.inr (Or.inl hw')))
      · rw [h] at hr
        obtain ⟨v', hv', hdir⟩ := hstep_neg u
        have heqv : v' = v := hF_inj _ _ (hv'.trans hr)
        subst heqv
        rcases hdir with hs | hw'
        · exact Or.inr (Or.inr (Or.inl hs))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hw')))
      · rw [h] at hr
        obtain ⟨v', hv', hl, hxd⟩ := hstep_hor u d hdU hd
        have heqv : v' = v := hF_inj _ _ (hv'.trans hr)
        subst heqv
        exact Or.inl ⟨hl, Or.inl hxd⟩
  exact HasSimpleThreeDecomp.transport F hF_bij hadj (hmodel t m hm_cond)

private def fold3 (A : FinAbelianGroup) (e0 e1 e2 : Fin A.order) (x : Fin 8) : Fin A.order :=
  A.add (if x.val.testBit 0 then e0 else A.zero)
    (A.add (if x.val.testBit 1 then e1 else A.zero)
      (if x.val.testBit 2 then e2 else A.zero))

private def fold4 (A : FinAbelianGroup) (e0 e1 e2 e3 : Fin A.order) (x : Fin 16) : Fin A.order :=
  A.add (if x.val.testBit 0 then e0 else A.zero)
    (A.add (if x.val.testBit 1 then e1 else A.zero)
      (A.add (if x.val.testBit 2 then e2 else A.zero)
        (if x.val.testBit 3 then e3 else A.zero)))

private theorem bit_xor_item (A : FinAbelianGroup) (e : Fin A.order) (he : A.add e e = A.zero)
    (b1 b2 : Bool) :
    (if (b1 ^^ b2) then e else A.zero) =
      A.add (if b1 then e else A.zero) (if b2 then e else A.zero) := by
  cases b1 <;> cases b2 <;> simp [A.zero_add, A.add_zero, he]

private theorem abel_swap4 (A : FinAbelianGroup) (a b c d : Fin A.order) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private theorem fold3_xor (A : FinAbelianGroup) (e0 e1 e2 : Fin A.order)
    (h0 : A.add e0 e0 = A.zero) (h1 : A.add e1 e1 = A.zero) (h2 : A.add e2 e2 = A.zero)
    (x y : Fin 8) :
    fold3 A e0 e1 e2 (xorFin (Or.inl rfl) x y) =
      A.add (fold3 A e0 e1 e2 x) (fold3 A e0 e1 e2 y) := by
  dsimp only [fold3, xorFin]
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor,
      bit_xor_item A e0 h0, bit_xor_item A e1 h1, bit_xor_item A e2 h2]
  rw [abel_swap4 A (if x.val.testBit 1 then e1 else A.zero), abel_swap4 A]

private theorem fold4_xor (A : FinAbelianGroup) (e0 e1 e2 e3 : Fin A.order)
    (h0 : A.add e0 e0 = A.zero) (h1 : A.add e1 e1 = A.zero)
    (h2 : A.add e2 e2 = A.zero) (h3 : A.add e3 e3 = A.zero)
    (x y : Fin 16) :
    fold4 A e0 e1 e2 e3 (xorFin (Or.inr rfl) x y) =
      A.add (fold4 A e0 e1 e2 e3 x) (fold4 A e0 e1 e2 e3 y) := by
  dsimp only [fold4, xorFin]
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor,
      bit_xor_item A e0 h0, bit_xor_item A e1 h1, bit_xor_item A e2 h2, bit_xor_item A e3 h3]
  rw [abel_swap4 A (if x.val.testBit 2 then e2 else A.zero), abel_swap4 A (if x.val.testBit 1 then e1 else A.zero), abel_swap4 A]

private theorem fold3_zero (A : FinAbelianGroup) (e0 e1 e2 : Fin A.order) :
    fold3 A e0 e1 e2 ⟨0, by decide⟩ = A.zero := by
  simp +decide [fold3, A.zero_add]

private theorem fold4_zero (A : FinAbelianGroup) (e0 e1 e2 e3 : Fin A.order) :
    fold4 A e0 e1 e2 e3 ⟨0, by decide⟩ = A.zero := by
  simp +decide [fold4, A.zero_add]

private theorem fold3_inj_of_ker (A : FinAbelianGroup) (e0 e1 e2 : Fin A.order)
    (h0 : A.add e0 e0 = A.zero) (h1 : A.add e1 e1 = A.zero) (h2 : A.add e2 e2 = A.zero)
    (hker : ∀ k : Fin 8, k.val ≠ 0 → fold3 A e0 e1 e2 k ≠ A.zero) :
    ∀ x y : Fin 8, fold3 A e0 e1 e2 x = fold3 A e0 e1 e2 y → x = y := by
  intro x y hxy
  by_cases heq : x = y
  · exact heq
  · exfalso
    let k : Fin 8 := xorFin (Or.inl rfl) x y
    have hk0 : k.val ≠ 0 := by
      intro hz
      apply heq
      apply Fin.ext
      have h1' : (x.val ^^^ y.val) ^^^ y.val = 0 ^^^ y.val := congrArg (· ^^^ y.val) hz
      simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using h1'
    apply hker k hk0
    rw [fold3_xor A e0 e1 e2 h0 h1 h2 x y, hxy]
    have hself := fold3_xor A e0 e1 e2 h0 h1 h2 y y
    have hz : xorFin (Or.inl rfl) y y = ⟨0, by decide⟩ := by
      apply Fin.ext; simp [xorFin, Nat.xor_self]
    rw [hz, fold3_zero] at hself
    exact hself.symm

private theorem fold4_inj_of_ker (A : FinAbelianGroup) (e0 e1 e2 e3 : Fin A.order)
    (h0 : A.add e0 e0 = A.zero) (h1 : A.add e1 e1 = A.zero)
    (h2 : A.add e2 e2 = A.zero) (h3 : A.add e3 e3 = A.zero)
    (hker : ∀ k : Fin 16, k.val ≠ 0 → fold4 A e0 e1 e2 e3 k ≠ A.zero) :
    ∀ x y : Fin 16, fold4 A e0 e1 e2 e3 x = fold4 A e0 e1 e2 e3 y → x = y := by
  intro x y hxy
  by_cases heq : x = y
  · exact heq
  · exfalso
    let k : Fin 16 := xorFin (Or.inr rfl) x y
    have hk0 : k.val ≠ 0 := by
      intro hz
      apply heq
      apply Fin.ext
      have h1' : (x.val ^^^ y.val) ^^^ y.val = 0 ^^^ y.val := congrArg (· ^^^ y.val) hz
      simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using h1'
    apply hker k hk0
    rw [fold4_xor A e0 e1 e2 e3 h0 h1 h2 h3 x y, hxy]
    have hself := fold4_xor A e0 e1 e2 e3 h0 h1 h2 h3 y y
    have hz : xorFin (Or.inr rfl) y y = ⟨0, by decide⟩ := by
      apply Fin.ext; simp [xorFin, Nat.xor_self]
    rw [hz, fold4_zero] at hself
    exact hself.symm

private def othersList (i₁ i₂ : Fin 6) : List (Fin 6) :=
  (List.finRange 6).filter (fun r => decide (r ≠ i₁ ∧ r ≠ i₂))

private def othersIdx (i₁ i₂ : Fin 6) (p : Fin 4) : Fin 6 :=
  (othersList i₁ i₂).getD p.val 0

private theorem othersIdx_ne : ∀ (i₁ i₂ : Fin 6), i₁ ≠ i₂ →
    ∀ p : Fin 4, othersIdx i₁ i₂ p ≠ i₁ ∧ othersIdx i₁ i₂ p ≠ i₂ := by decide

private theorem othersIdx_inj : ∀ (i₁ i₂ : Fin 6), i₁ ≠ i₂ →
    ∀ p q : Fin 4, othersIdx i₁ i₂ p = othersIdx i₁ i₂ q → p = q := by decide

private theorem othersIdx_cover : ∀ (i₁ i₂ : Fin 6), i₁ ≠ i₂ →
    ∀ r : Fin 6, r = i₁ ∨ r = i₂ ∨ ∃ p : Fin 4, othersIdx i₁ i₂ p = r := by decide

private theorem extract_four_inv (A : FinAbelianGroup) (S : SixRegCayley A)
    (i₁ i₂ : Fin 6) (hij : i₁ ≠ i₂)
    (hi₁ : ¬ A.IsInvolution (S.gens i₁))
    (hrest : ∀ j : Fin 6, j ≠ i₁ → j ≠ i₂ → A.IsInvolution (S.gens j)) :
    ∃ (u : Fin 4 → Fin A.order),
      (∀ p q : Fin 4, p ≠ q → u p ≠ u q) ∧
      (∀ p : Fin 4, A.IsInvolution (u p)) ∧
      S.gens i₂ = A.neg (S.gens i₁) ∧
      (∀ r : Fin 6, S.gens r = S.gens i₁ ∨ S.gens r = A.neg (S.gens i₁) ∨ ∃ p : Fin 4, S.gens r = u p) ∧
      (∀ p : Fin 4, ∃ r : Fin 6, S.gens r = u p) := by
  have hneg_i₁ : S.gens i₂ = A.neg (S.gens i₁) := by
    obtain ⟨j, hj⟩ := S.gens_neg_closed i₁
    have hj_ne1 : j ≠ i₁ := by
      intro heq
      rw [heq] at hj
      apply hi₁
      refine ⟨S.gens_ne_zero i₁, ?_⟩
      have h1 := A.add_right_neg (S.gens i₁)
      rw [hj] at h1
      exact h1
    have hj_eq2 : j = i₂ := by
      by_cases h2 : j = i₂
      · exact h2
      · exfalso
        have hinv_j := hrest j hj_ne1 h2
        apply hi₁
        refine ⟨S.gens_ne_zero i₁, ?_⟩
        have hneg_j : A.neg (S.gens j) = S.gens j := neg_eq_self_of_add_self A hinv_j.2
        have hsi : S.gens i₁ = S.gens j := by
          have h1 := congrArg A.neg hj
          rw [A.neg_neg, hneg_j] at h1
          exact h1
        rw [hsi]; exact hinv_j.2
    rw [← hj_eq2]; exact hj.symm
  let idx : Fin 4 → Fin 6 := othersIdx i₁ i₂
  refine ⟨fun p => S.gens (idx p), ?_, ?_, hneg_i₁, ?_, ?_⟩
  · intro p q hpq heq
    exact hpq (othersIdx_inj i₁ i₂ hij p q (S.gens_inj heq))
  · intro p
    exact hrest (idx p) (othersIdx_ne i₁ i₂ hij p).1 (othersIdx_ne i₁ i₂ hij p).2
  · intro r
    rcases othersIdx_cover i₁ i₂ hij r with rfl | rfl | ⟨p, hp⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hneg_i₁)
    · exact Or.inr (Or.inr ⟨p, by dsimp only [idx]; rw [hp]⟩)
  · intro p
    exact ⟨idx p, rfl⟩

private theorem pair_nz (A : FinAbelianGroup) {x y : Fin A.order}
    (hxx : A.add x x = A.zero) (hxy : x ≠ y) : A.add x y ≠ A.zero := by
  intro h
  apply hxy
  exact A.add_left_cancel (hxx.trans h.symm)

private theorem solve_weight3 (A : FinAbelianGroup) (S : SixRegCayley A)
    (a : Fin A.order) (ha_ni : ¬ A.IsInvolution a)
    (hgen_a : ∃ r : Fin 6, S.gens r = a) (hgen_na : ∃ r : Fin 6, S.gens r = A.neg a)
    (e0 e1 e2 : Fin A.order)
    (he0 : A.IsInvolution e0) (he1 : A.IsInvolution e1) (he2 : A.IsInvolution e2)
    (hne01 : e0 ≠ e1) (hne02 : e0 ≠ e2) (hne12 : e1 ≠ e2)
    (hne_sum : A.add e0 e1 ≠ e2)
    (hgen_in : ∀ r : Fin 6, S.gens r = a ∨ S.gens r = A.neg a ∨
      S.gens r = e0 ∨ S.gens r = e1 ∨ S.gens r = A.add e0 e1 ∨ S.gens r = e2)
    (he0_in : ∃ r : Fin 6, S.gens r = e0) (he1_in : ∃ r : Fin 6, S.gens r = e1)
    (he01_in : ∃ r : Fin 6, S.gens r = A.add e0 e1) (he2_in : ∃ r : Fin 6, S.gens r = e2) :
    HasThreeHamiltonDecomp A S := by
  have hker : ∀ k : Fin 8, k.val ≠ 0 → fold3 A e0 e1 e2 k ≠ A.zero := by
    intro k hk0
    have hcases : ∀ x : Fin 8, x.val ≠ 0 → x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
    rcases hcases k hk0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp +decide [fold3, A.zero_add, A.add_zero, he0.1]
    · simp +decide [fold3, A.zero_add, A.add_zero, he1.1]
    · simp +decide [fold3, A.add_zero]; exact pair_nz A he0.2 hne01
    · simp +decide [fold3, A.zero_add, he2.1]
    · simp +decide [fold3, A.zero_add]; exact pair_nz A he0.2 hne02
    · simp +decide [fold3, A.zero_add]; exact pair_nz A he1.2 hne12
    · simp +decide [fold3]
      intro h; apply hne_sum; apply add_right_cancel A (z := e2)
      rw [A.add_assoc, h, he2.2]
  have hf1 : fold3 A e0 e1 e2 ⟨1, by decide⟩ = e0 := by simp +decide [fold3, A.zero_add, A.add_zero]
  have hf2 : fold3 A e0 e1 e2 ⟨2, by decide⟩ = e1 := by simp +decide [fold3, A.zero_add, A.add_zero]
  have hf3 : fold3 A e0 e1 e2 ⟨3, by decide⟩ = A.add e0 e1 := by simp +decide [fold3, A.add_zero]
  have hf4 : fold3 A e0 e1 e2 ⟨4, by decide⟩ = e2 := by simp +decide [fold3, A.zero_add]
  refine lift_from_xor_fibre (by decide) (Or.inl rfl) [1, 2, 3, 4] (by decide) a ha_ni
    (fold3 A e0 e1 e2) (fold3_inj_of_ker A e0 e1 e2 he0.2 he1.2 he2.2 hker)
    (fold3_zero A e0 e1 e2) (fold3_xor A e0 e1 e2 he0.2 he1.2 he2.2) ?_ hgen_a hgen_na ?_
    fourInv_u1234_all
  · intro r
    rcases hgen_in r with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨1, by decide, by decide, h.trans hf1.symm⟩)
    · exact Or.inr (Or.inr ⟨2, by decide, by decide, h.trans hf2.symm⟩)
    · exact Or.inr (Or.inr ⟨3, by decide, by decide, h.trans hf3.symm⟩)
    · exact Or.inr (Or.inr ⟨4, by decide, by decide, h.trans hf4.symm⟩)
  · intro d hdU hd
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdU; exact hdU
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [hf1]; exact he0_in
    · rw [hf2]; exact he1_in
    · rw [hf3]; exact he01_in
    · rw [hf4]; exact he2_in

end FourInv

/-- Corollary 4 (Four involutions): every connected simple 6-regular abelian Cayley graph
    presented with 4 involutions has a 3-Hamilton-cycle decomposition (zero external hypotheses). -/
theorem cor4_four_involutions (A : FinAbelianGroup) (S : SixRegCayley A)
    (hinv : ∃ (i₁ i₂ : Fin 6), i₁ ≠ i₂ ∧ ¬ A.IsInvolution (S.gens i₁) ∧
      ¬ A.IsInvolution (S.gens i₂) ∧
      ∀ j : Fin 6, j ≠ i₁ → j ≠ i₂ → A.IsInvolution (S.gens j)) :
    HasThreeHamiltonDecomp A S := by
  classical
  obtain ⟨i₁, i₂, hij, hi₁, _, hrest⟩ := hinv
  obtain ⟨u, hu_inj, hu_inv, hneg_i₁, hgen_in, hu_mem⟩ :=
    FourInv.extract_four_inv A S i₁ i₂ hij hi₁ hrest
  let a := S.gens i₁
  have hgen_a : ∃ r : Fin 6, S.gens r = a := ⟨i₁, rfl⟩
  have hgen_na : ∃ r : Fin 6, S.gens r = A.neg a := ⟨i₂, hneg_i₁⟩
  let u0 := u 0
  let u1 := u 1
  let u2 := u 2
  let u3 := u 3
  have hi0 := hu_inv 0
  have hi1 := hu_inv 1
  have hi2 := hu_inv 2
  have hi3 := hu_inv 3
  have hne : ∀ p q : Fin 4, p ≠ q → u p ≠ u q := hu_inj
  have hgen_in4 : ∀ r : Fin 6, S.gens r = a ∨ S.gens r = A.neg a ∨
      S.gens r = u0 ∨ S.gens r = u1 ∨ S.gens r = u2 ∨ S.gens r = u3 := by
    intro r
    rcases hgen_in r with h | h | ⟨p, hp⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hp4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
      rcases hp4 p with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl hp))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))
  by_cases hker4 : ∀ k : Fin 16, k.val ≠ 0 → FourInv.fold4 A u0 u1 u2 u3 k ≠ A.zero
  · have hf1 : FourInv.fold4 A u0 u1 u2 u3 ⟨1, by decide⟩ = u0 := by simp +decide [FourInv.fold4, A.zero_add, A.add_zero]
    have hf2 : FourInv.fold4 A u0 u1 u2 u3 ⟨2, by decide⟩ = u1 := by simp +decide [FourInv.fold4, A.zero_add, A.add_zero]
    have hf4 : FourInv.fold4 A u0 u1 u2 u3 ⟨4, by decide⟩ = u2 := by simp +decide [FourInv.fold4, A.zero_add, A.add_zero]
    have hf8 : FourInv.fold4 A u0 u1 u2 u3 ⟨8, by decide⟩ = u3 := by simp +decide [FourInv.fold4, A.zero_add]
    refine FourInv.lift_from_xor_fibre (by decide) (Or.inr rfl) [1, 2, 4, 8] (by decide) a hi₁
      (FourInv.fold4 A u0 u1 u2 u3)
      (FourInv.fold4_inj_of_ker A u0 u1 u2 u3 hi0.2 hi1.2 hi2.2 hi3.2 hker4)
      (FourInv.fold4_zero A u0 u1 u2 u3)
      (FourInv.fold4_xor A u0 u1 u2 u3 hi0.2 hi1.2 hi2.2 hi3.2) ?_ hgen_a hgen_na ?_
      fourInv_u1248_all
    · intro r
      rcases hgen_in4 r with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨1, by decide, by decide, h.trans hf1.symm⟩)
      · exact Or.inr (Or.inr ⟨2, by decide, by decide, h.trans hf2.symm⟩)
      · exact Or.inr (Or.inr ⟨4, by decide, by decide, h.trans hf4.symm⟩)
      · exact Or.inr (Or.inr ⟨8, by decide, by decide, h.trans hf8.symm⟩)
    · intro d hdU hd
      have hcases : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hdU; exact hdU
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [hf1]; exact hu_mem 0
      · rw [hf2]; exact hu_mem 1
      · rw [hf4]; exact hu_mem 2
      · rw [hf8]; exact hu_mem 3
  · have hexk : ∃ k : Fin 16, k.val ≠ 0 ∧ FourInv.fold4 A u0 u1 u2 u3 k = A.zero :=
      Classical.byContradiction fun hne' =>
        hker4 (fun k hk0 hzero => hne' ⟨k, hk0, hzero⟩)
    obtain ⟨k, hk0, hkz⟩ := hexk
    have hk_cases : ∀ x : Fin 16, x.val ≠ 0 → x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨
        x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 := by decide
    rcases hk_cases k hk0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp +decide [FourInv.fold4, A.zero_add, A.add_zero] at hkz; exact False.elim (hi0.1 hkz)
    · simp +decide [FourInv.fold4, A.zero_add, A.add_zero] at hkz; exact False.elim (hi1.1 hkz)
    · simp +decide [FourInv.fold4, A.zero_add, A.add_zero] at hkz; exact False.elim (FourInv.pair_nz A hi0.2 (hne 0 1 (by decide)) hkz)
    · simp +decide [FourInv.fold4, A.zero_add, A.add_zero] at hkz; exact False.elim (hi2.1 hkz)
    · simp +decide [FourInv.fold4, A.zero_add, A.add_zero] at hkz; exact False.elim (FourInv.pair_nz A hi0.2 (hne 0 2 (by decide)) hkz)
    · simp +decide [FourInv.fold4, A.zero_add, A.add_zero] at hkz; exact False.elim (FourInv.pair_nz A hi1.2 (hne 1 2 (by decide)) hkz)
    · simp +decide [FourInv.fold4, A.add_zero] at hkz
      have hu2_eq : u2 = A.add u0 u1 := by
        apply FourInv.add_right_cancel A (z := u2)
        rw [hi2.2, A.add_assoc, hkz]
      refine FourInv.solve_weight3 A S a hi₁ hgen_a hgen_na u0 u1 u3 hi0 hi1 hi3
        (hne 0 1 (by decide)) (hne 0 3 (by decide)) (hne 1 3 (by decide))
        (by rw [← hu2_eq]; exact hne 2 3 (by decide)) ?_ (hu_mem 0) (hu_mem 1)
        (by rw [← hu2_eq]; exact hu_mem 2) (hu_mem 3)
      intro r; rcases hgen_in4 r with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.trans hu2_eq)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · simp +decide [FourInv.fold4, A.zero_add] at hkz; exact False.elim (hi3.1 hkz)
    · simp +decide [FourInv.fold4, A.zero_add] at hkz; exact False.elim (FourInv.pair_nz A hi0.2 (hne 0 3 (by decide)) hkz)
    · simp +decide [FourInv.fold4, A.zero_add] at hkz; exact False.elim (FourInv.pair_nz A hi1.2 (hne 1 3 (by decide)) hkz)
    · simp +decide [FourInv.fold4, A.zero_add] at hkz
      have hu3_eq : u3 = A.add u0 u1 := by
        apply FourInv.add_right_cancel A (z := u3)
        rw [hi3.2, A.add_assoc, hkz]
      refine FourInv.solve_weight3 A S a hi₁ hgen_a hgen_na u0 u1 u2 hi0 hi1 hi2
        (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))
        (by rw [← hu3_eq]; exact hne 3 2 (by decide)) ?_ (hu_mem 0) (hu_mem 1)
        (by rw [← hu3_eq]; exact hu_mem 3) (hu_mem 2)
      intro r; rcases hgen_in4 r with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.trans hu3_eq)))))
    · simp +decide [FourInv.fold4, A.zero_add] at hkz; exact False.elim (FourInv.pair_nz A hi2.2 (hne 2 3 (by decide)) hkz)
    · simp +decide [FourInv.fold4, A.zero_add] at hkz
      have hu3_eq : u3 = A.add u0 u2 := by
        apply FourInv.add_right_cancel A (z := u3)
        rw [hi3.2, A.add_assoc, hkz]
      refine FourInv.solve_weight3 A S a hi₁ hgen_a hgen_na u0 u2 u1 hi0 hi2 hi1
        (hne 0 2 (by decide)) (hne 0 1 (by decide)) (hne 2 1 (by decide))
        (by rw [← hu3_eq]; exact hne 3 1 (by decide)) ?_ (hu_mem 0) (hu_mem 2)
        (by rw [← hu3_eq]; exact hu_mem 3) (hu_mem 1)
      intro r; rcases hgen_in4 r with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.trans hu3_eq)))))
    · simp +decide [FourInv.fold4, A.zero_add] at hkz
      have hu3_eq : u3 = A.add u1 u2 := by
        apply FourInv.add_right_cancel A (z := u3)
        rw [hi3.2, A.add_assoc, hkz]
      refine FourInv.solve_weight3 A S a hi₁ hgen_a hgen_na u1 u2 u0 hi1 hi2 hi0
        (hne 1 2 (by decide)) (hne 1 0 (by decide)) (hne 2 0 (by decide))
        (by rw [← hu3_eq]; exact hne 3 0 (by decide)) ?_ (hu_mem 1) (hu_mem 2)
        (by rw [← hu3_eq]; exact hu_mem 3) (hu_mem 0)
      intro r; rcases hgen_in4 r with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.trans hu3_eq)))))
    · simp +decide [FourInv.fold4] at hkz
      have hu3_eq : u3 = A.add u0 (A.add u1 u2) := by
        apply FourInv.add_right_cancel A (z := u3)
        rw [hi3.2, A.add_assoc, A.add_assoc, hkz]
      have hker3 : ∀ j : Fin 8, j.val ≠ 0 → FourInv.fold3 A u0 u1 u2 j ≠ A.zero := by
        intro j hj0
        have hj_cases : ∀ x : Fin 8, x.val ≠ 0 → x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
        rcases hj_cases j hj0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp +decide [FourInv.fold3, A.zero_add, A.add_zero]; exact hi0.1
        · simp +decide [FourInv.fold3, A.zero_add, A.add_zero]; exact hi1.1
        · simp +decide [FourInv.fold3, A.add_zero]; exact FourInv.pair_nz A hi0.2 (hne 0 1 (by decide))
        · simp +decide [FourInv.fold3, A.zero_add]; exact hi2.1
        · simp +decide [FourInv.fold3, A.zero_add]; exact FourInv.pair_nz A hi0.2 (hne 0 2 (by decide))
        · simp +decide [FourInv.fold3, A.zero_add]; exact FourInv.pair_nz A hi1.2 (hne 1 2 (by decide))
        · simp +decide [FourInv.fold3]; rw [← hu3_eq]; exact hi3.1
      have hf1 : FourInv.fold3 A u0 u1 u2 ⟨1, by decide⟩ = u0 := by simp +decide [FourInv.fold3, A.zero_add, A.add_zero]
      have hf2 : FourInv.fold3 A u0 u1 u2 ⟨2, by decide⟩ = u1 := by simp +decide [FourInv.fold3, A.zero_add, A.add_zero]
      have hf4 : FourInv.fold3 A u0 u1 u2 ⟨4, by decide⟩ = u2 := by simp +decide [FourInv.fold3, A.zero_add]
      have hf7 : FourInv.fold3 A u0 u1 u2 ⟨7, by decide⟩ = u3 := by
        simp +decide [FourInv.fold3, hu3_eq]
      refine FourInv.lift_from_xor_fibre (by decide) (Or.inl rfl) [1, 2, 4, 7] (by decide) a hi₁
        (FourInv.fold3 A u0 u1 u2)
        (FourInv.fold3_inj_of_ker A u0 u1 u2 hi0.2 hi1.2 hi2.2 hker3)
        (FourInv.fold3_zero A u0 u1 u2)
        (FourInv.fold3_xor A u0 u1 u2 hi0.2 hi1.2 hi2.2) ?_ hgen_a hgen_na ?_
        fourInv_u1247_all
      · intro r
        rcases hgen_in4 r with h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨1, by decide, by decide, h.trans hf1.symm⟩)
        · exact Or.inr (Or.inr ⟨2, by decide, by decide, h.trans hf2.symm⟩)
        · exact Or.inr (Or.inr ⟨4, by decide, by decide, h.trans hf4.symm⟩)
        · exact Or.inr (Or.inr ⟨7, by decide, by decide, h.trans hf7.symm⟩)
      · intro d hdU hd
        have hcases : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 7 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hdU; exact hdU
        rcases hcases with rfl | rfl | rfl | rfl
        · rw [hf1]; exact hu_mem 0
        · rw [hf2]; exact hu_mem 1
        · rw [hf4]; exact hu_mem 2
        · rw [hf7]; exact hu_mem 3

end AlspachSixReg
