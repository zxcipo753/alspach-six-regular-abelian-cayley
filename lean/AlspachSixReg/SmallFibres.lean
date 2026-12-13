import AlspachSixReg.SpecGate
import AlspachSixReg.Reflection
import AlspachSixReg.MirrorExtension
import AlspachSixReg.FourInvolutions
import AlspachSixReg.TwistedBundle
import AlspachSixReg.SmallGroupClassify
import AlspachSixReg.SmallFibreDispatch

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace AlspachSixReg

namespace SmallFibresImpl

open SmallClassify
open SmallDispatch

private def maskRec (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => if p k then maskRec p k ||| (1 <<< k) else maskRec p k

private theorem testBit_one_shift (k i : Nat) :
    Nat.testBit (1 <<< k) i = Nat.beq k i := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : k ≤ i
  · rw [decide_eq_true h, Bool.true_and]
    cases hd : i - k with
    | zero =>
      have heq : k = i := by omega
      subst heq; simp
    | succ d =>
      rw [SmallDispatch.nat_beq_false_of_ne (by omega : k ≠ i), Nat.testBit_succ]
      simp
  · rw [decide_eq_false h, Bool.false_and]
    exact (SmallDispatch.nat_beq_false_of_ne (by omega : k ≠ i)).symm

private theorem testBit_maskRec (p : Nat → Bool) (w i : Nat) :
    Nat.testBit (maskRec p w) i = (decide (i < w) && p i) := by
  induction w with
  | zero => simp [maskRec]
  | succ k ih =>
    simp only [maskRec]
    cases hpk : p k
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hi : i < k
      · have hi' : i < k + 1 := by omega
        simp [hi, hi']
      · by_cases heq : i = k
        · subst heq; simp [hpk]
        · have hi' : ¬ i < k + 1 := by omega
          simp [hi, hi']
    · simp only [↓reduceIte, Nat.testBit_or, ih, testBit_one_shift]
      by_cases hi : i < k
      · have hi' : i < k + 1 := by omega
        have hne : k ≠ i := by omega
        simp [hi, hi', SmallDispatch.nat_beq_false_of_ne hne]
      · by_cases heq : i = k
        · subst heq; simp [hpk]
        · have hi' : ¬ i < k + 1 := by omega
          have hne : k ≠ i := by omega
          simp [hi, hi', SmallDispatch.nat_beq_false_of_ne hne]

private theorem bitAt_maskRec (p : Nat → Bool) (w i : Nat) :
    bitAt (maskRec p w) i = (decide (i < w) && p i) := by
  rw [bitAt_eq_testBit, testBit_maskRec]

private theorem bool_beq_of_eq {a b : Bool} (h : a = b) : Bool.beq a b = true := by
  subst h; cases a <;> rfl

private theorem maskRec_lt_two_pow (p : Nat → Bool) (w : Nat) :
    maskRec p w < 2 ^ w := by
  induction w with
  | zero => simp [maskRec]
  | succ k ih =>
    simp only [maskRec, Nat.pow_succ]
    cases p k
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have hshift : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
      rw [hshift]
      exact Nat.or_lt_two_pow (n := k + 1) (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega)

private theorem popcountAux_maskRec_eq_filter (w : Nat) (p : Fin w → Bool) :
    popcountAux (maskRec (fun i => if hi : i < w then p ⟨i, hi⟩ else false) w) w =
      ((List.finRange w).filter p).length := by
  let q : Nat → Bool := fun i => if hi : i < w then p ⟨i, hi⟩ else false
  have haux : ∀ k (hk : k ≤ w),
      popcountAux (maskRec q w) k =
        ((List.finRange w).filter (fun x => decide (x.val < k) && p x)).length := by
    intro k
    induction k with
    | zero =>
      intro _
      have hemp : (List.finRange w).filter (fun x : Fin w => decide (x.val < 0) && p x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x _
        simp
      rw [hemp]; rfl
    | succ j ih =>
      intro hj
      have hjw : j < w := by omega
      simp only [popcountAux, ih (by omega), bitAt_maskRec, decide_eq_true hjw, Bool.true_and, q,
        dite_eq_left hjw]
      let L1 := (List.finRange w).filter (fun x : Fin w => decide (x.val < j) && p x)
      let L2 := (List.finRange w).filter (fun x : Fin w => decide (x.val < j + 1) && p x)
      have hnd1 : L1.Nodup := (List.nodup_finRange w).filter _
      have hnd2 : L2.Nodup := (List.nodup_finRange w).filter _
      cases hpj : p ⟨j, hjw⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have heq : L1 = L2 := by
          apply List.filter_congr
          intro x _
          by_cases hxj : x.val = j
          · have : x = ⟨j, hjw⟩ := Fin.ext hxj
            subst this; simp [hpj]
          · have : (x.val < j) ↔ (x.val < j + 1) := by omega
            simp [this]
        exact congrArg List.length heq
      · simp only [↓reduceIte]
        have hnotmem : (⟨j, hjw⟩ : Fin w) ∉ L1 := by
          simp [L1, List.mem_filter]
        have hsub1 : (⟨j, hjw⟩ : Fin w) :: L1 ⊆ L2 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx1
          · simp [L2, List.mem_filter, List.mem_finRange, hpj]
          · simp only [L1, L2, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx1 ⊢
            exact ⟨hx1.1, by omega, hx1.2.2⟩
        have hsub2 : L2 ⊆ (⟨j, hjw⟩ : Fin w) :: L1 := by
          intro x hx
          simp only [L2, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx
          by_cases hxj : x.val = j
          · exact List.mem_cons.mpr (Or.inl (Fin.ext hxj))
          · exact List.mem_cons.mpr (Or.inr (by simp [L1, List.mem_filter, List.mem_finRange, hx.2.2]; omega))
        have hndc : ((⟨j, hjw⟩ : Fin w) :: L1).Nodup := List.nodup_cons.mpr ⟨hnotmem, hnd1⟩
        have h1 := hndc.length_le_of_subset hsub1
        have h2 := hnd2.length_le_of_subset hsub2
        simp only [List.length_cons] at h1 h2
        change L1.length + 1 = L2.length
        omega
  rw [haux w (Nat.le_refl w)]
  have heq : (List.finRange w).filter (fun x : Fin w => decide (x.val < w) && p x) =
      (List.finRange w).filter p := by
    apply List.filter_congr
    intro x _
    simp [x.isLt]
  rw [heq]

private theorem bitAt_stepReachInner_ge (M : SmallModel) (mask x s acc i : Nat) :
    bitAt acc i = true → bitAt (SmallDispatch.stepReachInner M mask x s acc) i = true := by
  induction s generalizing acc with
  | zero => exact id
  | succ k ih =>
    intro h
    simp only [SmallDispatch.stepReachInner]
    apply ih
    cases bitAt mask k
    · exact h
    · simp only [↓reduceIte, bitAt_setBit, h, Bool.or_true]

private theorem bitAt_stepReachInner_hit (M : SmallModel) (mask x s acc k : Nat)
    (hk : k < s) (hm : bitAt mask k = true) :
    bitAt (SmallDispatch.stepReachInner M mask x s acc) (M.addNat x k) = true := by
  induction s generalizing acc with
  | zero => omega
  | succ j ih =>
    simp only [SmallDispatch.stepReachInner]
    by_cases hkj : k = j
    · subst hkj
      apply bitAt_stepReachInner_ge
      simp [hm, bitAt_setBit]
    · exact ih _ (by omega)

private theorem bitAt_stepReachInner_lt (M : SmallModel) (mask x s acc i : Nat)
    (hi : M.order ≤ i) (hacc : bitAt acc i = false) :
    bitAt (SmallDispatch.stepReachInner M mask x s acc) i = false := by
  induction s generalizing acc with
  | zero => exact hacc
  | succ k ih =>
    simp only [SmallDispatch.stepReachInner]
    apply ih
    cases bitAt mask k
    · exact hacc
    · simp only [↓reduceIte, bitAt_setBit, hacc, Bool.or_false]
      have hlt := M.addNat_lt x k
      exact SmallDispatch.nat_beq_false_of_ne (by omega)

private theorem bitAt_stepReachOuter_ge (M : SmallModel) (mask r n acc i : Nat) :
    bitAt acc i = true → bitAt (SmallDispatch.stepReachOuter M mask r n acc) i = true := by
  induction n generalizing acc with
  | zero => exact id
  | succ k ih =>
    intro h
    simp only [SmallDispatch.stepReachOuter]
    apply ih
    cases bitAt r k
    · exact h
    · exact bitAt_stepReachInner_ge M mask k M.order acc i h

private theorem bitAt_stepReachOuter_step (M : SmallModel) (mask r n acc x s : Nat)
    (hx : x < n) (hrx : bitAt r x = true)
    (hs : s < M.order) (hms : bitAt mask s = true) :
    bitAt (SmallDispatch.stepReachOuter M mask r n acc) (M.addNat x s) = true := by
  induction n generalizing acc with
  | zero => omega
  | succ k ih =>
    simp only [SmallDispatch.stepReachOuter]
    by_cases hxk : x = k
    · subst hxk
      apply bitAt_stepReachOuter_ge
      simp only [hrx, ↓reduceIte]
      exact bitAt_stepReachInner_hit M mask x M.order acc s hs hms
    · exact ih _ (by omega)

private theorem bitAt_stepReachOuter_lt (M : SmallModel) (mask r n acc i : Nat)
    (hi : M.order ≤ i) (hacc : bitAt acc i = false) :
    bitAt (SmallDispatch.stepReachOuter M mask r n acc) i = false := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ k ih =>
    simp only [SmallDispatch.stepReachOuter]
    apply ih
    cases bitAt r k
    · exact hacc
    · exact bitAt_stepReachInner_lt M mask k M.order acc i hi hacc

private theorem popcount_le_of_imp (w r1 r2 : Nat)
    (himp : ∀ i, i < w → bitAt r1 i = true → bitAt r2 i = true) :
    popcountAux r1 w ≤ popcountAux r2 w := by
  induction w with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [popcountAux]
    have h1 := ih (fun i hi => himp i (by omega))
    cases hb1 : bitAt r1 k
    · cases bitAt r2 k <;> simp <;> omega
    · have hb2 := himp k (Nat.lt_succ_self k) hb1
      simp [hb2]; omega

private theorem popcount_lt_of_strict (w r1 r2 k0 : Nat) (hk0 : k0 < w)
    (himp : ∀ i, i < w → bitAt r1 i = true → bitAt r2 i = true)
    (hf : bitAt r1 k0 = false) (ht : bitAt r2 k0 = true) :
    popcountAux r1 w < popcountAux r2 w := by
  induction w with
  | zero => omega
  | succ k ih =>
    simp only [popcountAux]
    by_cases hkk : k0 = k
    · subst hkk
      have h1 := popcount_le_of_imp k0 r1 r2 (fun i hi => himp i (by omega))
      simp [hf, ht]; omega
    · have h1 := ih (by omega) (fun i hi => himp i (by omega))
      cases hb1 : bitAt r1 k
      · cases bitAt r2 k <;> simp <;> omega
      · have hb2 := himp k (Nat.lt_succ_self k) hb1
        simp [hb2]; omega

private theorem popcount_le_w (r w : Nat) : popcountAux r w ≤ w := by
  induction w with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [popcountAux]
    cases bitAt r k <;> simp <;> omega

private theorem popcount_eq_w_iff (r w : Nat) :
    popcountAux r w = w ↔ ∀ i, i < w → bitAt r i = true := by
  induction w with
  | zero => simp [popcountAux]
  | succ k ih =>
    simp only [popcountAux]
    have hle := popcount_le_w r k
    constructor
    · intro h i hi
      cases hb : bitAt r k
      · simp [hb] at h; omega
      · simp [hb] at h
        by_cases hik : i = k
        · subst hik; exact hb
        · exact ih.mp (by omega) i (by omega)
    · intro hall
      have hk := hall k (Nat.lt_succ_self k)
      have hprev := ih.mpr (fun i hi => hall i (by omega))
      simp [hk, hprev]

private theorem reachIter_all_of_connected (M : SmallModel) (mask : Nat)
    (hconn : ∀ (P : Fin M.order → Prop), P ⟨0, M.order_pos⟩ →
      (∀ x s : Fin M.order, P x → bitAt mask s.val = true → P (M.add x s)) →
      ∀ x : Fin M.order, P x) :
    SmallDispatch.reachIter M mask M.order 1 = 2 ^ M.order - 1 := by
  let step (r : Nat) : Nat := SmallDispatch.stepReachOuter M mask r M.order r
  have hiter_eq : ∀ k r, SmallDispatch.reachIter M mask k r = Nat.repeat step k r := by
    intro k
    induction k with
    | zero => intro r; rfl
    | succ k ih =>
      intro r
      simp only [SmallDispatch.reachIter]
      by_cases hf : Nat.beq (step r) r = true
      · have heq : step r = r := Nat.eq_of_beq_eq_true hf
        change (if Nat.beq (step r) r then r else _) = _
        rw [hf]
        simp only [↓reduceIte]
        have hfix : ∀ j, Nat.repeat step j r = r := by
          intro j
          induction j with
          | zero => rfl
          | succ j ihj => simp only [Nat.repeat, ihj, heq]
        exact (hfix (k + 1)).symm
      · have hf' : Nat.beq (step r) r = false := by cases hb : Nat.beq (step r) r <;> simp_all
        change (if Nat.beq (step r) r then r else SmallDispatch.reachIter M mask k (step r)) = _
        rw [hf']
        simp only [Bool.false_eq_true, ↓reduceIte, ih]
        clear ih hf hf'
        induction k generalizing r with
        | zero => rfl
        | succ j ihj => exact congrArg step (ihj r)
  have hmono : ∀ r i, bitAt r i = true → bitAt (step r) i = true := fun r i h =>
    bitAt_stepReachOuter_ge M mask r M.order r i h
  have hlt_bound : ∀ r, (∀ i, M.order ≤ i → bitAt r i = false) →
      ∀ i, M.order ≤ i → bitAt (step r) i = false := fun r hr i hi =>
    bitAt_stepReachOuter_lt M mask r M.order r i hi (hr i hi)
  have h0_lt : ∀ i, M.order ≤ i → bitAt 1 i = false := fun i hi => by
    rw [bitAt_eq_testBit]
    have hpos := M.order_pos
    cases i with
    | zero => omega
    | succ d => simp [Nat.testBit_succ]
  have hbound_k : ∀ k i, M.order ≤ i → bitAt (SmallDispatch.reachIter M mask k 1) i = false := by
    intro k
    rw [hiter_eq]
    induction k with
    | zero => exact h0_lt
    | succ j ih => exact hlt_bound _ ih
  have h0_in : ∀ k, bitAt (SmallDispatch.reachIter M mask k 1) 0 = true := by
    intro k
    rw [hiter_eq]
    induction k with
    | zero => exact (by decide : bitAt 1 0 = true)
    | succ j ih => exact hmono _ 0 ih
  have hgrow : ∀ k, popcountAux (SmallDispatch.reachIter M mask k 1) M.order = M.order ∨
      k + 1 ≤ popcountAux (SmallDispatch.reachIter M mask k 1) M.order := by
    intro k
    rw [hiter_eq]
    induction k with
    | zero =>
      right
      have h1 : popcountAux 0 M.order < popcountAux 1 M.order :=
        popcount_lt_of_strict M.order 0 1 0 M.order_pos (fun _ _ h => by simp [bitAt] at h) (by decide) (by decide)
      change 0 + 1 ≤ popcountAux 1 M.order
      omega
    | succ j ih =>
      let r := Nat.repeat step j 1
      change popcountAux (step r) M.order = M.order ∨ j + 2 ≤ popcountAux (step r) M.order
      rcases ih with hfull | hge
      · left
        change popcountAux r M.order = M.order at hfull
        have hle1 := popcount_le_w (step r) M.order
        have hle2 := popcount_le_of_imp M.order r (step r) (fun i _ => hmono r i)
        omega
      · change j + 1 ≤ popcountAux r M.order at hge
        by_cases hclosed : ∀ x s : Fin M.order,
            bitAt r x.val = true → bitAt mask s.val = true →
            bitAt r (M.add x s).val = true
        · left
          have hr0 : bitAt r 0 = true := by
            change bitAt (Nat.repeat step j 1) 0 = true
            rw [← hiter_eq]; exact h0_in j
          have hall := hconn (fun x => bitAt r x.val = true) hr0 hclosed
          have hfull : popcountAux r M.order = M.order :=
            (popcount_eq_w_iff r M.order).mpr (fun i hi => hall ⟨i, hi⟩)
          have hle1 := popcount_le_w (step r) M.order
          have hle2 := popcount_le_of_imp M.order r (step r) (fun i _ => hmono r i)
          omega
        · right
          classical
          have hex : ∃ x s : Fin M.order, bitAt r x.val = true ∧ bitAt mask s.val = true ∧
              bitAt r (M.add x s).val = false := by
            apply Classical.byContradiction
            intro hno
            apply hclosed
            intro x s hx hs
            cases hval : bitAt r (M.add x s).val
            · exact False.elim (hno ⟨x, s, hx, hs, hval⟩)
            · rfl
          obtain ⟨x, s, hx, hs, hf⟩ := hex
          have ht : bitAt (step r) (M.add x s).val = true :=
            bitAt_stepReachOuter_step M mask r M.order r x.val s.val x.isLt hx s.isLt hs
          have hlt := popcount_lt_of_strict M.order r (step r) (M.add x s).val (M.add x s).isLt
            (fun i _ => hmono r i) hf ht
          omega
  have hfull : popcountAux (SmallDispatch.reachIter M mask M.order 1) M.order = M.order := by
    rcases hgrow M.order with h | h
    · exact h
    · have hle := popcount_le_w (SmallDispatch.reachIter M mask M.order 1) M.order
      omega
  have hall := (popcount_eq_w_iff _ M.order).mp hfull
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← bitAt_eq_testBit, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < M.order
  · rw [decide_eq_true hi, hall i hi]
  · rw [decide_eq_false hi, hbound_k M.order i (by omega)]

-- Closure of ComplementMember under add and neg
private theorem comp_add (A : FinAbelianGroup) (S : SixRegCayley A) (c : Fin A.order)
    {u v : Fin A.order} (hu : ComplementMember A S c u) (hv : ComplementMember A S c v) :
    ComplementMember A S c (A.add u v) := by
  induction hv with
  | zero => rw [A.add_zero]; exact hu
  | step r _ h1 h2 ih =>
    rw [← A.add_assoc]
    exact ComplementMember.step r ih h1 h2

private theorem comp_neg (A : FinAbelianGroup) (S : SixRegCayley A) (c : Fin A.order)
    {v : Fin A.order} (hv : ComplementMember A S c v) :
    ComplementMember A S c (A.neg v) := by
  induction hv with
  | zero => rw [A.neg_zero]; exact ComplementMember.zero
  | step r _ h1 h2 ih =>
    rw [A.neg_add]
    obtain ⟨r', hr'⟩ := S.gens_neg_closed r
    rw [hr']
    refine ComplementMember.step r' ih ?_ ?_
    · intro h
      have : A.neg (S.gens r) = c := hr'.trans h
      have : S.gens r = A.neg c := by rw [← A.neg_neg (S.gens r), this]
      exact h2 this
    · intro h
      have : A.neg (S.gens r) = A.neg c := hr'.trans h
      have : S.gens r = c := by rw [← A.neg_neg (S.gens r), this, A.neg_neg]
      exact h1 this

private theorem nsmul_neg_eq (A : FinAbelianGroup) (a : Fin A.order) (k : Nat) :
    nsmul A k (A.neg a) = A.neg (nsmul A k a) := by
  induction k with
  | zero => simp [nsmul, A.neg_zero]
  | succ j ih => simp [nsmul, ih, A.neg_add]

private theorem least_pos_mem (P : Nat → Prop) {k : Nat} (hk : 0 < k) (hpk : P k) :
    ∃ m, 0 < m ∧ P m ∧ ∀ j, 0 < j → j < m → ¬ P j := by
  classical
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j, 0 < j ∧ j < k ∧ P j
    · obtain ⟨j, hj0, hjk, hpj⟩ := h
      exact ih j hjk hj0 hpj
    · exact ⟨k, hk, hpk, fun j hj0 hjk hpj => h ⟨j, hj0, hjk, hpj⟩⟩

private theorem emb_zero (M : SmallModel) (G : FinAbelianGroup) (iso : ModelIso M G) :
    iso.f ⟨0, M.order_pos⟩ = G.zero := by
  have hz : M.add ⟨0, M.order_pos⟩ ⟨0, M.order_pos⟩ = ⟨0, M.order_pos⟩ := by
    cases M <;> decide
  have h1 := iso.hom ⟨0, M.order_pos⟩ ⟨0, M.order_pos⟩
  rw [hz] at h1
  apply G.add_left_cancel (x := iso.f ⟨0, M.order_pos⟩)
  rw [G.add_zero]
  exact h1.symm

private theorem emb_neg (M : SmallModel) (G : FinAbelianGroup) (iso : ModelIso M G)
    (x : Fin M.order) :
    iso.f (modelNeg M x) = G.neg (iso.f x) := by
  have hsum : M.add x (modelNeg M x) = ⟨0, M.order_pos⟩ := Fin.ext (modelNegNat_add_zero M x)
  have h1 := iso.hom x (modelNeg M x)
  rw [hsum, emb_zero] at h1
  apply G.add_left_cancel (x := iso.f x)
  rw [G.add_right_neg]
  exact h1.symm

end SmallFibresImpl

theorem theorem2_small_quartic_fibres : SmallQuarticFibreHypothesis := by
  intro A S c hc_mem hc_noninv hbound
  classical
  obtain ⟨r_c, hr_c⟩ := hc_mem
  obtain ⟨r_nc, hr_nc⟩ := S.gens_neg_closed r_c
  have hnc_eq : S.gens r_nc = A.neg c := hr_nc.symm.trans (congrArg A.neg hr_c)
  have hr_ne : r_c ≠ r_nc := by
    intro heq
    have h1 : c = A.neg c := hr_c.symm.trans ((congrArg S.gens heq).trans hnc_eq)
    apply hc_noninv
    exact (congrArg (A.add c) h1).trans (A.add_right_neg c)
  -- Build subgroup H of ComplementMember A S c
  let elemsH : List (Fin A.order) :=
    (List.finRange A.order).filter (fun v => decide (ComplementMember A S c v))
  have hmemH : ∀ v : Fin A.order, v ∈ elemsH ↔ ComplementMember A S c v := by
    intro v; simp [elemsH, List.mem_filter, List.mem_finRange]
  have hndH : elemsH.Nodup := (List.nodup_finRange A.order).filter _
  let w := elemsH.length
  have h5 : 5 ≤ w := by
    let five : List (Fin A.order) := A.zero :: ((List.finRange 6).filter (fun r => decide (r ≠ r_c ∧ r ≠ r_nc))).map S.gens
    have hsub : five ⊆ elemsH := by
      intro v hv
      rw [hmemH]
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ComplementMember.zero
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv'
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hr
        have h1 : S.gens r ≠ c := fun h => hr.1 (S.gens_inj (h.trans hr_c.symm))
        have h2 : S.gens r ≠ A.neg c := fun h => hr.2 (S.gens_inj (h.trans hnc_eq.symm))
        have hz := ComplementMember.step r ComplementMember.zero h1 h2
        rwa [A.zero_add] at hz
    have hnd5 : five.Nodup := by
      apply List.nodup_cons.mpr
      constructor
      · intro hm
        obtain ⟨r, _, hr0⟩ := List.mem_map.mp hm
        exact S.gens_ne_zero r hr0
      · exact List.pairwise_map.mpr
          (((List.nodup_finRange 6).filter _).imp (fun h e => h (S.gens_inj e)))
    have hlen_filt : ((List.finRange 6).filter (fun r => decide (r ≠ r_c ∧ r ≠ r_nc))).length = 4 := by
      have hfin : ∀ a b : Fin 6, a ≠ b →
          ((List.finRange 6).filter (fun r => decide (r ≠ a ∧ r ≠ b))).length = 4 := by decide
      exact hfin r_c r_nc hr_ne
    have hle := hnd5.length_le_of_subset hsub
    simp only [five, List.length_cons, List.length_map, hlen_filt] at hle
    exact hle
  have h16 : w ≤ 16 := by
    obtain ⟨xs, hxs⟩ := hbound
    have hsub : elemsH ⊆ (List.finRange 16).map xs := by
      intro v hv
      obtain ⟨t, ht⟩ := hxs v ((hmemH v).mp hv)
      exact List.mem_map.mpr ⟨t, List.mem_finRange t, ht⟩
    have hle := hndH.length_le_of_subset hsub
    simpa only [List.length_map, List.length_finRange] using hle
  -- Construct FinAbelianGroup structure on H
  let ι : Fin w → Fin A.order := fun i => elemsH[i.val]
  have hι_mem : ∀ i : Fin w, ComplementMember A S c (ι i) := fun i =>
    (hmemH (elemsH[i.val])).mp (List.getElem_mem i.isLt)
  have hι_inj : ∀ i j : Fin w, ι i = ι j → i = j := fun i j h =>
    Fin.ext (List.nodup_iff_eq_of_getElem_eq.mp hndH i.val j.val i.isLt j.isLt h)
  have hι_surj : ∀ v : Fin A.order, ComplementMember A S c v → ∃ i : Fin w, ι i = v := fun v hv => by
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp ((hmemH v).mpr hv)
    exact ⟨⟨k, hk⟩, heq⟩
  let invH (v : Fin A.order) (hv : ComplementMember A S c v) : Fin w :=
    Classical.choose (hι_surj v hv)
  have hι_inv : ∀ v hv, ι (invH v hv) = v := fun v hv => Classical.choose_spec (hι_surj v hv)
  let H_grp : FinAbelianGroup :=
    { order := w
      order_pos := by omega
      zero := invH A.zero ComplementMember.zero
      add := fun x y => invH (A.add (ι x) (ι y)) (SmallFibresImpl.comp_add A S c (hι_mem x) (hι_mem y))
      neg := fun x => invH (A.neg (ι x)) (SmallFibresImpl.comp_neg A S c (hι_mem x))
      add_assoc := fun x y z => hι_inj _ _ (by simp only [hι_inv, A.add_assoc])
      add_comm := fun x y => hι_inj _ _ (by simp only [hι_inv, A.add_comm])
      zero_add := fun x => hι_inj _ _ (by simp only [hι_inv, A.zero_add])
      add_left_neg := fun x => hι_inj _ _ (by simp only [hι_inv, A.add_left_neg]) }
  have hι_zero : ι H_grp.zero = A.zero := hι_inv A.zero ComplementMember.zero
  have hι_add : ∀ x y : Fin w, ι (H_grp.add x y) = A.add (ι x) (ι y) := fun x y =>
    hι_inv (A.add (ι x) (ι y)) (SmallFibresImpl.comp_add A S c (hι_mem x) (hι_mem y))
  -- Classify H_grp
  rcases classify_small_abelian H_grp h5 h16 with helem2 | ⟨M, ⟨iso⟩⟩
  · -- Branch 1: H is elementary 2-group -> S has exact 4 involutions -> cor4_four_involutions!
    refine cor4_four_involutions A S ⟨r_c, r_nc, hr_ne, ?_, ?_, ?_⟩
    · intro hinv
      exact hc_noninv (hr_c ▸ hinv.2)
    · intro hinv
      apply hc_noninv
      have h2 := hnc_eq ▸ hinv.2
      rw [← A.neg_add] at h2
      rw [← A.neg_neg (A.add c c), h2, A.neg_zero]
    · intro j hj1 hj2
      have h1 : S.gens j ≠ c := fun h => hj1 (S.gens_inj (h.trans hr_c.symm))
      have h2 : S.gens j ≠ A.neg c := fun h => hj2 (S.gens_inj (h.trans hnc_eq.symm))
      have hjH : ComplementMember A S c (S.gens j) := by
        have := ComplementMember.step j ComplementMember.zero h1 h2
        rwa [A.zero_add] at this
      obtain ⟨x, hx⟩ := hι_surj (S.gens j) hjH
      refine ⟨S.gens_ne_zero j, ?_⟩
      rw [← hx, ← hι_add, helem2 x, hι_zero]
  · -- Branch 2: M ≅ H_grp
    let emb : Fin M.order → Fin A.order := fun x => ι (iso.f x)
    have hemb_inj : ∀ x y : Fin M.order, emb x = emb y → x = y := fun x y h =>
      iso.bij.1 x y (hι_inj _ _ h)
    have hemb_mem : ∀ x : Fin M.order, ComplementMember A S c (emb x) := fun x => hι_mem (iso.f x)
    have hemb_surj : ∀ v : Fin A.order, ComplementMember A S c v → ∃ x : Fin M.order, emb x = v := by
      intro v hv
      obtain ⟨i, rfl⟩ := hι_surj v hv
      obtain ⟨x, rfl⟩ := iso.bij.2 i
      exact ⟨x, rfl⟩
    have hemb_zero : emb ⟨0, M.order_pos⟩ = A.zero := by
      change ι (iso.f ⟨0, M.order_pos⟩) = A.zero
      rw [SmallFibresImpl.emb_zero M H_grp iso, hι_zero]
    have hemb_add : ∀ x y : Fin M.order, emb (M.add x y) = A.add (emb x) (emb y) := fun x y => by
      change ι (iso.f (M.add x y)) = A.add (ι (iso.f x)) (ι (iso.f y))
      rw [iso.hom, hι_add]
    have hemb_neg : ∀ x : Fin M.order, emb (SmallDispatch.modelNeg M x) = A.neg (emb x) := fun x => by
      change ι (iso.f (SmallDispatch.modelNeg M x)) = A.neg (ι (iso.f x))
      rw [SmallFibresImpl.emb_neg M H_grp iso]
      exact hι_inv (A.neg (ι (iso.f x))) (SmallFibresImpl.comp_neg A S c (hι_mem (iso.f x)))
    -- Least positive m with nsmul A m c ∈ H
    have hord_pos : 0 < SmallClassify.ord A c := (SmallClassify.ord_spec A c).1
    have hord_mem : ComplementMember A S c (SmallClassify.nsmul A (SmallClassify.ord A c) c) := by
      rw [(SmallClassify.ord_spec A c).2.1]; exact ComplementMember.zero
    obtain ⟨m, hm_pos, hm_mem, hm_min⟩ :=
      SmallFibresImpl.least_pos_mem (fun k => ComplementMember A S c (SmallClassify.nsmul A k c)) hord_pos hord_mem
    obtain ⟨t, ht⟩ := hemb_surj _ hm_mem
    by_cases hm1 : m = 1
    · -- Subcase m = 1: c ∈ H, so H = A, order(A) = M.order, use dispatch_small_order!
      have hcH : ComplementMember A S c c := by
        subst hm1; simpa [SmallClassify.nsmul, A.add_zero] using hm_mem
      have hncH : ComplementMember A S c (A.neg c) := SmallFibresImpl.comp_neg A S c hcH
      have hallH : ∀ v : Fin A.order, ComplementMember A S c v := by
        intro v
        suffices ∀ z, CayleyReach A S.gens A.zero z → ComplementMember A S c z from this v (S.connected A.zero v)
        intro z hz
        induction hz with
        | refl => exact ComplementMember.zero
        | step _ hadj ih =>
          obtain ⟨r, rfl⟩ := hadj
          by_cases h1 : S.gens r = c
          · rw [h1]; exact SmallFibresImpl.comp_add A S c ih hcH
          · by_cases h2 : S.gens r = A.neg c
            · rw [h2]; exact SmallFibresImpl.comp_add A S c ih hncH
            · exact ComplementMember.step r ih h1 h2
      have hemb_bij : IsBijective emb := ⟨hemb_inj, fun v => hemb_surj v (hallH v)⟩
      let p : Fin M.order → Bool := fun x => decide (∃ r : Fin 6, S.gens r = emb x)
      let mask : Nat := SmallFibresImpl.maskRec (fun i => if hi : i < M.order then p ⟨i, hi⟩ else false) M.order
      have htb : ∀ x : Fin M.order, SmallDispatch.bitAt mask x.val = true ↔ ∃ r : Fin 6, S.gens r = emb x := by
        intro x
        simp only [mask, SmallFibresImpl.bitAt_maskRec, decide_eq_true x.isLt, Bool.true_and,
          dite_eq_left x.isLt, p, decide_eq_true_eq]
      have h_inv : SmallDispatch.isInvClosedMask M mask = true := by
        simp only [SmallDispatch.isInvClosedMask, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · apply Nat.blt_eq.mpr
          exact SmallFibresImpl.maskRec_lt_two_pow _ M.order
        · cases hb : SmallDispatch.bitAt mask 0
          · rfl
          · exfalso
            obtain ⟨r, hr⟩ := (htb ⟨0, M.order_pos⟩).mp hb
            exact S.gens_ne_zero r (hr.trans hemb_zero)
        · rw [allLt_iff]
          intro i hi
          apply SmallFibresImpl.bool_beq_of_eq
          apply Bool.eq_iff_iff.mpr
          change SmallDispatch.bitAt mask (⟨i, hi⟩ : Fin M.order).val = true ↔
            SmallDispatch.bitAt mask (SmallDispatch.modelNeg M ⟨i, hi⟩).val = true
          rw [htb ⟨i, hi⟩, htb (SmallDispatch.modelNeg M ⟨i, hi⟩)]
          constructor
          · rintro ⟨r, hr⟩
            obtain ⟨r', hr'⟩ := S.gens_neg_closed r
            exact ⟨r', hr'.symm.trans ((congrArg A.neg hr).trans (hemb_neg ⟨i, hi⟩).symm)⟩
          · rintro ⟨r, hr⟩
            obtain ⟨r', hr'⟩ := S.gens_neg_closed r
            refine ⟨r', hr'.symm.trans ?_⟩
            rw [hr, hemb_neg, A.neg_neg]
      have h_val : SmallDispatch.isValidMask M 6 mask = true := by
        simp only [SmallDispatch.isValidMask, Bool.and_eq_true, Nat.beq_eq]
        constructor
        · rw [SmallFibresImpl.popcountAux_maskRec_eq_filter]
          -- Bijection between Fin 6 and filter p (finRange M.order)
          let lift : Fin 6 → Fin M.order := fun r => Classical.choose (hemb_surj (S.gens r) (hallH (S.gens r)))
          have hlift : ∀ r, emb (lift r) = S.gens r := fun r => Classical.choose_spec (hemb_surj (S.gens r) (hallH (S.gens r)))
          have hlift_inj : Function.Injective lift := fun r1 r2 h =>
            S.gens_inj ((hlift r1).symm.trans ((congrArg emb h).trans (hlift r2)))
          have hnd1 : ((List.finRange 6).map lift).Nodup :=
            List.pairwise_map.mpr ((List.nodup_finRange 6).imp (fun h e => h (hlift_inj e)))
          have hnd2 : ((List.finRange M.order).filter p).Nodup := (List.nodup_finRange M.order).filter _
          have hsub1 : (List.finRange 6).map lift ⊆ (List.finRange M.order).filter p := by
            intro x hx
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
            simp only [List.mem_filter, List.mem_finRange, true_and, p, decide_eq_true_eq]
            exact ⟨r, (hlift r).symm⟩
          have hsub2 : (List.finRange M.order).filter p ⊆ (List.finRange 6).map lift := by
            intro x hx
            simp only [List.mem_filter, List.mem_finRange, true_and, p, decide_eq_true_eq] at hx
            obtain ⟨r, hr⟩ := hx
            exact List.mem_map.mpr ⟨r, List.mem_finRange r, hemb_inj _ _ ((hlift r).trans hr)⟩
          have h1 := hnd1.length_le_of_subset hsub1
          have h2 := hnd2.length_le_of_subset hsub2
          simp only [List.length_map, List.length_finRange] at h1 h2
          omega
        · apply SmallFibresImpl.reachIter_all_of_connected
          intro P hP0 hPstep x
          have hreach := S.connected A.zero (emb x)
          suffices ∀ z, CayleyReach A S.gens A.zero z → ∀ y, emb y = z → P y from this (emb x) hreach x rfl
          intro z hz
          induction hz with
          | refl =>
            intro y hy
            have hy0 : y = ⟨0, M.order_pos⟩ := hemb_inj _ _ (hy.trans hemb_zero.symm)
            rw [hy0]; exact hP0
          | step _ hadj ih =>
            intro y hy
            obtain ⟨r, hr⟩ := hadj
            obtain ⟨u, hu⟩ := hemb_surj _ (hallH _)
            obtain ⟨s, hs⟩ := hemb_surj (S.gens r) (hallH (S.gens r))
            have hPu := ih u hu
            have hms : SmallDispatch.bitAt mask s.val = true := (htb s).mpr ⟨r, hs.symm⟩
            have hy_eq : y = M.add u s := hemb_inj _ _ (by rw [hy, hemb_add, hu, hs, hr])
            rw [hy_eq]; exact hPstep u s hPu hms
      have hadj : ∀ x y : Fin M.order, SmallDispatch.maskAdj M mask x y ↔ CayleyAdj A S.gens (emb x) (emb y) := by
        intro x y
        constructor
        · rintro ⟨s, hs, rfl⟩
          obtain ⟨r, hr⟩ := (htb s).mp hs
          exact ⟨r, (congrArg (A.add (emb x)) hr).trans (hemb_add x s).symm⟩
        · rintro ⟨r, hr⟩
          obtain ⟨s, hs⟩ := hemb_surj (S.gens r) (hallH (S.gens r))
          refine ⟨s, (htb s).mpr ⟨r, hs.symm⟩, hemb_inj _ _ ?_⟩
          rw [hemb_add, hs, hr]
      exact HasSimpleThreeDecomp.transport emb hemb_bij hadj (SmallDispatch.dispatch_small_order M mask h_inv h_val)
    · -- Subcase m ≥ 2: Layered Cayley graph over fibre M with twist t, use dispatch_small_fibre!
      have hm2 : 2 ≤ m := by omega
      have hm_cond : if t.val = 0 then 3 ≤ m else 2 ≤ m := by
        by_cases ht0 : t.val = 0
        · simp only [ht0, ↓reduceIte]
          apply Classical.byContradiction
          intro hm_lt
          have hm_eq2 : m = 2 := by omega
          apply hc_noninv
          have ht_eq0 : t = ⟨0, M.order_pos⟩ := Fin.ext ht0
          have h1 : SmallClassify.nsmul A 2 c = A.zero := by
            rw [← hm_eq2, ← ht, ht_eq0, hemb_zero]
          simpa [SmallClassify.nsmul, A.add_zero] using h1
        · simp only [ht0, ↓reduceIte]; exact hm2
      let p : Fin M.order → Bool := fun x =>
        decide (∃ r : Fin 6, S.gens r = emb x ∧ S.gens r ≠ c ∧ S.gens r ≠ A.neg c)
      let mask : Nat := SmallFibresImpl.maskRec (fun i => if hi : i < M.order then p ⟨i, hi⟩ else false) M.order
      have htb : ∀ x : Fin M.order, SmallDispatch.bitAt mask x.val = true ↔
          ∃ r : Fin 6, S.gens r = emb x ∧ S.gens r ≠ c ∧ S.gens r ≠ A.neg c := by
        intro x
        simp only [mask, SmallFibresImpl.bitAt_maskRec, decide_eq_true x.isLt, Bool.true_and,
          dite_eq_left x.isLt, p, decide_eq_true_eq]
      have h_inv : SmallDispatch.isInvClosedMask M mask = true := by
        simp only [SmallDispatch.isInvClosedMask, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · apply Nat.blt_eq.mpr
          exact SmallFibresImpl.maskRec_lt_two_pow _ M.order
        · cases hb : SmallDispatch.bitAt mask 0
          · rfl
          · exfalso
            obtain ⟨r, hr, _, _⟩ := (htb ⟨0, M.order_pos⟩).mp hb
            exact S.gens_ne_zero r (hr.trans hemb_zero)
        · rw [allLt_iff]
          intro i hi
          apply SmallFibresImpl.bool_beq_of_eq
          apply Bool.eq_iff_iff.mpr
          change SmallDispatch.bitAt mask (⟨i, hi⟩ : Fin M.order).val = true ↔
            SmallDispatch.bitAt mask (SmallDispatch.modelNeg M ⟨i, hi⟩).val = true
          rw [htb ⟨i, hi⟩, htb (SmallDispatch.modelNeg M ⟨i, hi⟩)]
          constructor
          · rintro ⟨r, hr, h1, h2⟩
            obtain ⟨r', hr'⟩ := S.gens_neg_closed r
            refine ⟨r', hr'.symm.trans ((congrArg A.neg hr).trans (hemb_neg ⟨i, hi⟩).symm), ?_, ?_⟩
            · intro h; exact h2 (by rw [← A.neg_neg (S.gens r), hr', h])
            · intro h; exact h1 (by rw [← A.neg_neg (S.gens r), hr', h, A.neg_neg])
          · rintro ⟨r, hr, h1, h2⟩
            obtain ⟨r', hr'⟩ := S.gens_neg_closed r
            refine ⟨r', hr'.symm.trans (by rw [hr, hemb_neg, A.neg_neg]), ?_, ?_⟩
            · intro h; exact h2 (by rw [← A.neg_neg (S.gens r), hr', h])
            · intro h; exact h1 (by rw [← A.neg_neg (S.gens r), hr', h, A.neg_neg])
      have h_val : SmallDispatch.isValidMask M 4 mask = true := by
        simp only [SmallDispatch.isValidMask, Bool.and_eq_true, Nat.beq_eq]
        constructor
        · rw [SmallFibresImpl.popcountAux_maskRec_eq_filter]
          let goodR : List (Fin 6) := (List.finRange 6).filter (fun r => decide (r ≠ r_c ∧ r ≠ r_nc))
          have hgood_mem : ∀ r : Fin 6, r ∈ goodR ↔ S.gens r ≠ c ∧ S.gens r ≠ A.neg c := by
            intro r
            simp only [goodR, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 (S.gens_inj (h.trans hr_c.symm)),
                                    fun h => h2 (S.gens_inj (h.trans hnc_eq.symm))⟩,
                   fun ⟨h1, h2⟩ => ⟨fun h => h1 ((congrArg S.gens h).trans hr_c),
                                    fun h => h2 ((congrArg S.gens h).trans hnc_eq)⟩⟩
          have hgood_H : ∀ r : Fin 6, r ∈ goodR → ComplementMember A S c (S.gens r) := fun r hr => by
            obtain ⟨h1, h2⟩ := (hgood_mem r).mp hr
            have := ComplementMember.step r ComplementMember.zero h1 h2
            rwa [A.zero_add] at this
          let lift : Fin 6 → Fin M.order := fun r =>
            if hr : r ∈ goodR then Classical.choose (hemb_surj (S.gens r) (hgood_H r hr)) else ⟨0, M.order_pos⟩
          have hlift : ∀ r (hr : r ∈ goodR), emb (lift r) = S.gens r := fun r hr => by
            simp only [lift, dite_eq_left hr]
            exact Classical.choose_spec (hemb_surj (S.gens r) (hgood_H r hr))
          have hnd1 : (goodR.map lift).Nodup := by
            apply List.pairwise_map.mpr
            have hndg : goodR.Nodup := (List.nodup_finRange 6).filter _
            have hpw := List.pairwise_iff_getElem.mp hndg
            refine List.pairwise_iff_getElem.mpr ?_
            intro i j hi hj hij heq
            have hri : goodR[i] ∈ goodR := List.getElem_mem hi
            have hrj : goodR[j] ∈ goodR := List.getElem_mem hj
            have hgen := (hlift _ hri).symm.trans ((congrArg emb heq).trans (hlift _ hrj))
            exact hpw i j hi hj hij (S.gens_inj hgen)
          have hnd2 : ((List.finRange M.order).filter p).Nodup := (List.nodup_finRange M.order).filter _
          have hsub1 : goodR.map lift ⊆ (List.finRange M.order).filter p := by
            intro x hx
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
            obtain ⟨h1, h2⟩ := (hgood_mem r).mp hr
            simp only [List.mem_filter, List.mem_finRange, true_and, p, decide_eq_true_eq]
            exact ⟨r, (hlift r hr).symm, h1, h2⟩
          have hsub2 : (List.finRange M.order).filter p ⊆ goodR.map lift := by
            intro x hx
            simp only [List.mem_filter, List.mem_finRange, true_and, p, decide_eq_true_eq] at hx
            obtain ⟨r, hr, h1, h2⟩ := hx
            have hrg : r ∈ goodR := (hgood_mem r).mpr ⟨h1, h2⟩
            exact List.mem_map.mpr ⟨r, hrg, hemb_inj _ _ ((hlift r hrg).trans hr)⟩
          have hlen_g : goodR.length = 4 := by
            have hfin : ∀ a b : Fin 6, a ≠ b →
                ((List.finRange 6).filter (fun r => decide (r ≠ a ∧ r ≠ b))).length = 4 := by decide
            exact hfin r_c r_nc hr_ne
          have h1 := hnd1.length_le_of_subset hsub1
          have h2 := hnd2.length_le_of_subset hsub2
          rw [List.length_map, hlen_g] at h1 h2
          omega
        · apply SmallFibresImpl.reachIter_all_of_connected
          intro P hP0 hPstep x
          suffices ∀ v, ComplementMember A S c v → ∀ y, emb y = v → P y from
            this (emb x) (hemb_mem x) x rfl
          intro v hv
          induction hv with
          | zero =>
            intro y hy
            have hy0 : y = ⟨0, M.order_pos⟩ := hemb_inj _ _ (hy.trans hemb_zero.symm)
            rw [hy0]; exact hP0
          | step r hprev h1 h2 ih =>
            intro y hy
            obtain ⟨u, hu⟩ := hemb_surj _ hprev
            have hsrH : ComplementMember A S c (S.gens r) := by
              have := ComplementMember.step r ComplementMember.zero h1 h2
              rwa [A.zero_add] at this
            obtain ⟨s, hs⟩ := hemb_surj (S.gens r) hsrH
            have hPu := ih u hu
            have hms : SmallDispatch.bitAt mask s.val = true := (htb s).mpr ⟨r, hs.symm, h1, h2⟩
            have hy_eq : y = M.add u s := hemb_inj _ _ (by rw [hy, hemb_add, hu, hs])
            rw [hy_eq]; exact hPstep u s hPu hms
      -- Build layered bijection F : Fin (m * M.order) → Fin A.order
      have hw : 0 < M.order := M.order_pos
      let F : Fin (m * M.order) → Fin A.order := fun u =>
        A.add (emb (Mirror.pos hw u).2) (SmallClassify.nsmul A (Mirror.pos hw u).1 c)
      have hF_pack : ∀ (l : Nat) (hl : l < m) (x : Fin M.order),
          F (Mirror.pack l hl x) = A.add (emb x) (SmallClassify.nsmul A l c) := by
        intro l hl x
        simp only [F, Mirror.pos_pack]
      have hF_inj : ∀ u v : Fin (m * M.order), F u = F v → u = v := by
        intro u v huv
        have hlu : (Mirror.pos hw u).1 < m := (Nat.div_lt_iff_lt_mul hw).mpr u.isLt
        have hlv : (Mirror.pos hw v).1 < m := (Nat.div_lt_iff_lt_mul hw).mpr v.isLt
        have hle_eq : ∀ (a b : Fin (m * M.order)),
            (Mirror.pos hw a).1 ≤ (Mirror.pos hw b).1 → F a = F b → a = b := by
          intro a b hle hab
          have hla : (Mirror.pos hw a).1 < m := (Nat.div_lt_iff_lt_mul hw).mpr a.isLt
          have hlb : (Mirror.pos hw b).1 < m := (Nat.div_lt_iff_lt_mul hw).mpr b.isLt
          let d := (Mirror.pos hw b).1 - (Mirror.pos hw a).1
          have hd_add : (Mirror.pos hw a).1 + d = (Mirror.pos hw b).1 := by omega
          have h1 : A.add (emb (Mirror.pos hw a).2) (SmallClassify.nsmul A (Mirror.pos hw a).1 c) =
              A.add (A.add (emb (Mirror.pos hw b).2) (SmallClassify.nsmul A d c))
                (SmallClassify.nsmul A (Mirror.pos hw a).1 c) := by
            change F a = _
            rw [hab]
            change A.add (emb (Mirror.pos hw b).2) (SmallClassify.nsmul A (Mirror.pos hw b).1 c) = _
            rw [← hd_add, SmallClassify.nsmul_add, A.add_comm (SmallClassify.nsmul A (Mirror.pos hw a).1 c),
              ← A.add_assoc]
          have h2 : emb (Mirror.pos hw a).2 = A.add (emb (Mirror.pos hw b).2) (SmallClassify.nsmul A d c) :=
            SmallClassify.add_right_cancel A h1
          have h3 : SmallClassify.nsmul A d c = A.add (emb (Mirror.pos hw a).2) (A.neg (emb (Mirror.pos hw b).2)) := by
            rw [h2, A.add_comm (emb (Mirror.pos hw b).2), A.add_assoc, A.add_right_neg, A.add_zero]
          have hdH : ComplementMember A S c (SmallClassify.nsmul A d c) := by
            rw [h3]
            exact SmallFibresImpl.comp_add A S c (hemb_mem _) (SmallFibresImpl.comp_neg A S c (hemb_mem _))
          have hd0 : d = 0 := by
            apply Classical.byContradiction
            intro hdne
            exact hm_min d (by omega) (by omega) hdH
          have hl_eq : (Mirror.pos hw a).1 = (Mirror.pos hw b).1 := by omega
          have hx_eq : (Mirror.pos hw a).2 = (Mirror.pos hw b).2 := by
            apply hemb_inj
            rw [h2, hd0, SmallClassify.nsmul, A.add_zero]
          exact Mirror.pos_inj hw (Prod.ext hl_eq hx_eq)
        by_cases hle : (Mirror.pos hw u).1 ≤ (Mirror.pos hw v).1
        · exact hle_eq u v hle huv
        · exact (hle_eq v u (by omega) huv.symm).symm
      have hstep_pos : ∀ u : Fin (m * M.order), ∃ v : Fin (m * M.order),
          F v = A.add (F u) c ∧
          (Mirror.Straight (Mirror.pos hw u) (Mirror.pos hw v) ∨
           Mirror.Wrap m (fun x => M.add x t) (Mirror.pos hw u) (Mirror.pos hw v)) := by
        intro u
        let l := (Mirror.pos hw u).1
        let x := (Mirror.pos hw u).2
        have hl : l < m := (Nat.div_lt_iff_lt_mul hw).mpr u.isLt
        by_cases hlast : l + 1 < m
        · refine ⟨Mirror.pack (l + 1) hlast x, ?_, Or.inl ?_⟩
          · rw [hF_pack (l + 1) hlast x]
            change A.add (emb x) (A.add c (SmallClassify.nsmul A l c)) = A.add (A.add (emb x) (SmallClassify.nsmul A l c)) c
            rw [A.add_assoc, A.add_comm c (SmallClassify.nsmul A l c)]
          · rw [Mirror.pos_pack]; exact ⟨rfl, rfl⟩
        · have hlm : l + 1 = m := by omega
          refine ⟨Mirror.pack 0 (by omega) (M.add x t), ?_, Or.inr ?_⟩
          · rw [hF_pack 0 (by omega) (M.add x t), SmallClassify.nsmul, A.add_zero, hemb_add, ht, ← hlm]
            change A.add (emb x) (A.add c (SmallClassify.nsmul A l c)) = A.add (A.add (emb x) (SmallClassify.nsmul A l c)) c
            rw [A.add_assoc, A.add_comm c (SmallClassify.nsmul A l c)]
          · rw [Mirror.pos_pack]; exact ⟨hlm, rfl, rfl⟩
      have hstep_neg : ∀ u : Fin (m * M.order), ∃ v : Fin (m * M.order),
          F v = A.add (F u) (A.neg c) ∧
          (Mirror.Straight (Mirror.pos hw v) (Mirror.pos hw u) ∨
           Mirror.Wrap m (fun x => M.add x t) (Mirror.pos hw v) (Mirror.pos hw u)) := by
        intro u
        let l := (Mirror.pos hw u).1
        let x := (Mirror.pos hw u).2
        have hl : l < m := (Nat.div_lt_iff_lt_mul hw).mpr u.isLt
        by_cases hl0 : l = 0
        · refine ⟨Mirror.pack (m - 1) (by omega) (M.add x (SmallDispatch.modelNeg M t)), ?_, Or.inr ?_⟩
          · rw [hF_pack (m - 1) (by omega), hemb_add, hemb_neg, ht]
            have hm_split : SmallClassify.nsmul A m c = A.add c (SmallClassify.nsmul A (m - 1) c) := by
              calc SmallClassify.nsmul A m c = SmallClassify.nsmul A ((m - 1) + 1) c :=
                    congrArg (fun k => SmallClassify.nsmul A k c) (by omega)
                _ = A.add c (SmallClassify.nsmul A (m - 1) c) := rfl
            change A.add (A.add (emb x) (A.neg (SmallClassify.nsmul A m c))) (SmallClassify.nsmul A (m - 1) c) =
              A.add (A.add (emb x) (SmallClassify.nsmul A l c)) (A.neg c)
            rw [hl0, SmallClassify.nsmul, A.add_zero, hm_split, A.neg_add, A.add_assoc, A.add_assoc,
              A.add_left_neg, A.add_zero]
          · rw [Mirror.pos_pack]
            refine ⟨by omega, hl0, ?_⟩
            apply hemb_inj
            rw [hemb_add, hemb_add, hemb_neg, A.add_assoc, A.add_left_neg, A.add_zero]
        · refine ⟨Mirror.pack (l - 1) (by omega) x, ?_, Or.inl ?_⟩
          · rw [hF_pack (l - 1) (by omega) x]
            have hl_split : SmallClassify.nsmul A l c = A.add c (SmallClassify.nsmul A (l - 1) c) := by
              calc SmallClassify.nsmul A l c = SmallClassify.nsmul A ((l - 1) + 1) c :=
                    congrArg (fun k => SmallClassify.nsmul A k c) (by omega)
                _ = A.add c (SmallClassify.nsmul A (l - 1) c) := rfl
            change A.add (emb x) (SmallClassify.nsmul A (l - 1) c) = A.add (A.add (emb x) (SmallClassify.nsmul A l c)) (A.neg c)
            rw [hl_split, A.add_assoc, A.add_assoc, A.add_comm (SmallClassify.nsmul A (l - 1) c) (A.neg c),
              ← A.add_assoc c (A.neg c), A.add_right_neg, A.zero_add]
          · rw [Mirror.pos_pack]; exact ⟨by omega, rfl⟩
      have hstep_hor : ∀ (u : Fin (m * M.order)) (s : Fin M.order), SmallDispatch.bitAt mask s.val = true →
          ∃ v : Fin (m * M.order), F v = A.add (F u) (emb s) ∧
            (Mirror.pos hw u).1 = (Mirror.pos hw v).1 ∧ SmallDispatch.maskAdj M mask (Mirror.pos hw u).2 (Mirror.pos hw v).2 := by
        intro u s hs
        let l := (Mirror.pos hw u).1
        let x := (Mirror.pos hw u).2
        have hl : l < m := (Nat.div_lt_iff_lt_mul hw).mpr u.isLt
        refine ⟨Mirror.pack l hl (M.add x s), ?_, ?_⟩
        · rw [hF_pack l hl, hemb_add]
          change A.add (A.add (emb x) (emb s)) (SmallClassify.nsmul A l c) =
            A.add (A.add (emb x) (SmallClassify.nsmul A l c)) (emb s)
          rw [A.add_assoc, A.add_assoc, A.add_comm (emb s) (SmallClassify.nsmul A l c)]
        · rw [Mirror.pos_pack]; exact ⟨rfl, ⟨s, hs, rfl⟩⟩
      have hF_surj : ∀ y : Fin A.order, ∃ u : Fin (m * M.order), F u = y := by
        intro y
        have h0 : ∃ u : Fin (m * M.order), F u = A.zero :=
          ⟨Mirror.pack 0 (by omega) ⟨0, hw⟩, by rw [hF_pack, SmallClassify.nsmul, hemb_zero, A.zero_add]⟩
        suffices ∀ z, CayleyReach A S.gens A.zero z → ∃ u : Fin (m * M.order), F u = z from
          this y (S.connected A.zero y)
        intro z hz
        induction hz with
        | refl => exact h0
        | step _ hadj ih =>
          obtain ⟨u, rfl⟩ := ih
          obtain ⟨r, rfl⟩ := hadj
          by_cases h1 : S.gens r = c
          · rw [h1]; obtain ⟨v, hv, _⟩ := hstep_pos u; exact ⟨v, hv⟩
          · by_cases h2 : S.gens r = A.neg c
            · rw [h2]; obtain ⟨v, hv, _⟩ := hstep_neg u; exact ⟨v, hv⟩
            · have hrH : ComplementMember A S c (S.gens r) := by
                have := ComplementMember.step r ComplementMember.zero h1 h2
                rwa [A.zero_add] at this
              obtain ⟨s, hs⟩ := hemb_surj (S.gens r) hrH
              have hms : SmallDispatch.bitAt mask s.val = true := (htb s).mpr ⟨r, hs.symm, h1, h2⟩
              rw [← hs]; obtain ⟨v, hv, _⟩ := hstep_hor u s hms; exact ⟨v, hv⟩
      have hF_bij : IsBijective F := ⟨hF_inj, hF_surj⟩
      have hadj : ∀ u v : Fin (m * M.order),
          layeredAdj m M.order hw (SmallDispatch.maskAdj M mask) (fun x => M.add x t) u v ↔
          CayleyAdj A S.gens (F u) (F v) := by
        intro u v
        constructor
        · intro h
          rcases h with ⟨hl, hd | hd⟩ | hs | hs | hw1 | hw2
          · obtain ⟨s, hs, hxs⟩ := hd
            obtain ⟨r, hr, _, _⟩ := (htb s).mp hs
            refine ⟨r, ?_⟩
            rw [hr]
            obtain ⟨v', hv', hl', hxs'⟩ := hstep_hor u s hs
            -- v' has pos = (u.1, u.2 + s) = pos v
            have heqv : v' = v := by
              apply Mirror.pos_inj hw
              have hpos_v' : Mirror.pos hw v' = ((Mirror.pos hw u).1, M.add (Mirror.pos hw u).2 s) := by
                have hlv : (Mirror.pos hw u).1 < m := (Nat.div_lt_iff_lt_mul hw).mpr u.isLt
                have hpack : F (Mirror.pack (Mirror.pos hw u).1 hlv (M.add (Mirror.pos hw u).2 s)) = F v' := by
                  rw [hF_pack, hemb_add, hv']
                  change A.add (A.add (emb (Mirror.pos hw u).2) (emb s)) (SmallClassify.nsmul A (Mirror.pos hw u).1 c) =
                    A.add (A.add (emb (Mirror.pos hw u).2) (SmallClassify.nsmul A (Mirror.pos hw u).1 c)) (emb s)
                  rw [A.add_assoc, A.add_assoc, A.add_comm (emb s)]
                rw [← hF_inj _ _ hpack, Mirror.pos_pack]
              rw [hpos_v']
              exact Prod.ext hl hxs
            rw [← heqv]; exact hv'.symm
          · obtain ⟨s, hs, hys⟩ := hd
            obtain ⟨r, hr, h1, h2⟩ := (htb s).mp hs
            obtain ⟨r', hr'⟩ := S.gens_neg_closed r
            refine ⟨r', ?_⟩
            have hsr' : S.gens r' = emb (SmallDispatch.modelNeg M s) :=
              hr'.symm.trans ((congrArg A.neg hr).trans (hemb_neg s).symm)
            rw [hsr']
            have hu_l : (Mirror.pos hw u).1 < m := (Nat.div_lt_iff_lt_mul hw).mpr u.isLt
            have hback : M.add (Mirror.pos hw u).2 (SmallDispatch.modelNeg M s) = (Mirror.pos hw v).2 := by
              apply hemb_inj
              rw [hemb_add, hemb_neg, ← hys, hemb_add, A.add_assoc, A.add_right_neg, A.add_zero]
            have hv_eq : v = Mirror.pack (Mirror.pos hw u).1 hu_l (M.add (Mirror.pos hw u).2 (SmallDispatch.modelNeg M s)) := by
              apply Mirror.pos_inj hw
              rw [Mirror.pos_pack]
              exact Prod.ext hl.symm hback.symm
            rw [hv_eq, hF_pack, hemb_add]
            change A.add (A.add (emb (Mirror.pos hw u).2) (SmallClassify.nsmul A (Mirror.pos hw u).1 c)) (emb (SmallDispatch.modelNeg M s)) =
              A.add (A.add (emb (Mirror.pos hw u).2) (emb (SmallDispatch.modelNeg M s))) (SmallClassify.nsmul A (Mirror.pos hw u).1 c)
            rw [A.add_assoc, A.add_assoc, A.add_comm (SmallClassify.nsmul A (Mirror.pos hw u).1 c)]
          · refine ⟨r_c, ?_⟩
            rw [hr_c]
            obtain ⟨v', hv', hdir⟩ := hstep_pos u
            have heqv : v' = v := by
              apply Mirror.pos_inj hw
              rcases hdir with hs' | hw'
              · exact Prod.ext (hs'.1.symm.trans hs.1) (hs'.2.symm.trans hs.2)
              · have hlt : (Mirror.pos hw v).1 < m := (Nat.div_lt_iff_lt_mul hw).mpr v.isLt; omega
            rw [← heqv]; exact hv'.symm
          · refine ⟨r_nc, ?_⟩
            rw [hnc_eq]
            obtain ⟨v', hv', hdir⟩ := hstep_neg u
            have heqv : v' = v := by
              apply Mirror.pos_inj hw
              rcases hdir with hs' | hw'
              · exact Prod.ext (by omega) (hs'.2.trans hs.2.symm)
              · have hlt : (Mirror.pos hw v).1 < m := (Nat.div_lt_iff_lt_mul hw).mpr v.isLt; omega
            rw [← heqv]; exact hv'.symm
          · refine ⟨r_c, ?_⟩
            rw [hr_c]
            obtain ⟨v', hv', hdir⟩ := hstep_pos u
            have heqv : v' = v := by
              apply Mirror.pos_inj hw
              rcases hdir with hs' | hw'
              · have hlt : (Mirror.pos hw v').1 < m := (Nat.div_lt_iff_lt_mul hw).mpr v'.isLt; omega
              · exact Prod.ext (hw'.2.1.trans hw1.2.1.symm) (hw'.2.2.symm.trans hw1.2.2)
            rw [← heqv]; exact hv'.symm
          · refine ⟨r_nc, ?_⟩
            rw [hnc_eq]
            obtain ⟨v', hv', hdir⟩ := hstep_neg u
            have heqv : v' = v := by
              apply Mirror.pos_inj hw
              rcases hdir with hs' | hw'
              · omega
              · refine Prod.ext (by omega) ?_
                apply hemb_inj
                have hadd : M.add (Mirror.pos hw v').2 t = M.add (Mirror.pos hw v).2 t :=
                  hw'.2.2.trans hw2.2.2.symm
                have haddA : A.add (emb (Mirror.pos hw v').2) (emb t) = A.add (emb (Mirror.pos hw v).2) (emb t) := by
                  rw [← hemb_add, ← hemb_add, hadd]
                exact SmallClassify.add_right_cancel A haddA
            rw [← heqv]; exact hv'.symm
        · rintro ⟨r, hr⟩
          by_cases h1 : S.gens r = c
          · rw [h1] at hr
            obtain ⟨v', hv', hdir⟩ := hstep_pos u
            have heqv : v' = v := hF_inj _ _ (hv'.trans hr)
            subst heqv
            rcases hdir with hs | hw'
            · exact Or.inr (Or.inl hs)
            · exact Or.inr (Or.inr (Or.inr (Or.inl hw')))
          · by_cases h2 : S.gens r = A.neg c
            · rw [h2] at hr
              obtain ⟨v', hv', hdir⟩ := hstep_neg u
              have heqv : v' = v := hF_inj _ _ (hv'.trans hr)
              subst heqv
              rcases hdir with hs | hw'
              · exact Or.inr (Or.inr (Or.inl hs))
              · exact Or.inr (Or.inr (Or.inr (Or.inr hw')))
            · have hrH : ComplementMember A S c (S.gens r) := by
                have := ComplementMember.step r ComplementMember.zero h1 h2
                rwa [A.zero_add] at this
              obtain ⟨s, hs⟩ := hemb_surj (S.gens r) hrH
              have hms : SmallDispatch.bitAt mask s.val = true := (htb s).mpr ⟨r, hs.symm, h1, h2⟩
              rw [← hs] at hr
              obtain ⟨v', hv', hl, hxd⟩ := hstep_hor u s hms
              have heqv : v' = v := hF_inj _ _ (hv'.trans hr)
              subst heqv
              exact Or.inl ⟨hl, Or.inl hxd⟩
      exact HasSimpleThreeDecomp.transport F hF_bij hadj (SmallDispatch.dispatch_small_fibre M mask t m h_inv h_val hm_cond)

end AlspachSixReg
