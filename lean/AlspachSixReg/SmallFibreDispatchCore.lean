import AlspachSixReg.SpecGate
import AlspachSixReg.Reflection
import AlspachSixReg.MirrorExtension
import AlspachSixReg.FastMirrorCheck
import AlspachSixReg.FourInvOrbits
import AlspachSixReg.SmallFibreHelper
import AlspachSixReg.SmallGroupClassify
import AlspachSixReg.SmallOrderCerts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace AlspachSixReg
namespace SmallDispatch

private def neg2 (d0 d1 a : Nat) : Nat :=
  (d0 - a % d0) % d0 + d0 * ((d1 - (a / d0) % d1) % d1)

private def neg224 (a : Nat) : Nat :=
  a % 2 + 2 * ((a / 2) % 2) + 4 * ((4 - (a / 4) % 4) % 4)

def modelNegNat : SmallModel → Nat → Nat
  | .z5, a => (5 - a % 5) % 5
  | .z6, a => (6 - a % 6) % 6
  | .z7, a => (7 - a % 7) % 7
  | .c2c4, a => neg2 2 4 a
  | .z8, a => (8 - a % 8) % 8
  | .c3c3, a => neg2 3 3 a
  | .z9, a => (9 - a % 9) % 9
  | .z10, a => (10 - a % 10) % 10
  | .z11, a => (11 - a % 11) % 11
  | .c2c6, a => neg2 2 6 a
  | .z12, a => (12 - a % 12) % 12
  | .z13, a => (13 - a % 13) % 13
  | .z14, a => (14 - a % 14) % 14
  | .z15, a => (15 - a % 15) % 15
  | .c2c2c4, a => neg224 a
  | .c2c8, a => neg2 2 8 a
  | .c4c4, a => neg2 4 4 a
  | .z16, a => (16 - a % 16) % 16

theorem modelNegNat_add_zero (M : SmallModel) (x : Fin M.order) :
    M.addNat x.val (modelNegNat M x.val) = 0 := by
  have hc : allLt M.order (fun a => Nat.beq (M.addNat a (modelNegNat M a)) 0) = true := by
    cases M <;> rfl
  exact Nat.eq_of_beq_eq_true ((allLt_iff M.order _).mp hc x.val x.isLt)

theorem modelNegNat_lt (M : SmallModel) (a : Nat) : modelNegNat M a < M.order := by
  cases M <;> simp only [modelNegNat, SmallModel.order, neg2, neg224] <;> omega

def modelNeg (M : SmallModel) (x : Fin M.order) : Fin M.order :=
  ⟨modelNegNat M x.val, modelNegNat_lt M x.val⟩

private theorem model_add_sub (M : SmallModel) (x y : Fin M.order) :
    M.addNat x.val (M.addNat y.val (modelNegNat M x.val)) = y.val := by
  have hc : allLt M.order (fun a => allLt M.order (fun b =>
      Nat.beq (M.addNat a (M.addNat b (modelNegNat M a))) b)) = true := by
    cases M <;> rfl
  exact Nat.eq_of_beq_eq_true ((allLt_iff M.order _).mp ((allLt_iff M.order _).mp hc x.val x.isLt) y.val y.isLt)

private theorem model_sub_add (M : SmallModel) (x s : Fin M.order) :
    M.addNat (M.addNat x.val s.val) (modelNegNat M x.val) = s.val := by
  have hc : allLt M.order (fun a => allLt M.order (fun b =>
      Nat.beq (M.addNat (M.addNat a b) (modelNegNat M a)) b)) = true := by
    cases M <;> rfl
  exact Nat.eq_of_beq_eq_true ((allLt_iff M.order _).mp ((allLt_iff M.order _).mp hc x.val x.isLt) s.val s.isLt)

/-- Pure C-primitive bit test using GMP `Nat.pow`/`Nat.div`/`Nat.mod` (no `Nat.bitwise`). -/
def bitAt (mask i : Nat) : Bool :=
  Nat.beq ((mask / 2 ^ i) % 2) 1

theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact False.elim (h (Nat.eq_of_beq_eq_true hb))

theorem bitAt_eq_testBit (mask i : Nat) : bitAt mask i = Nat.testBit mask i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold bitAt
  by_cases h : (mask / 2 ^ i) % 2 = 1
  · simp [h]
  · simp [nat_beq_false_of_ne h, h]

def setBit (acc v : Nat) : Nat :=
  if bitAt acc v then acc else acc + 2 ^ v

theorem bitAt_setBit (acc v i : Nat) :
    bitAt (setBit acc v) i = (Nat.beq i v || bitAt acc i) := by
  unfold setBit
  cases hbv : bitAt acc v
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hv0 : (acc / 2 ^ v) % 2 = 0 := by
      unfold bitAt at hbv
      have hne : (acc / 2 ^ v) % 2 ≠ 1 := fun h => by rw [h] at hbv; simp at hbv
      omega
    have hpowv : 0 < 2 ^ v := Nat.pow_pos (by decide)
    have hpowi : 0 < 2 ^ i := Nat.pow_pos (by decide)
    by_cases heq : i = v
    · subst heq
      have hdiv : (acc + 2 ^ i) / 2 ^ i = acc / 2 ^ i + 1 := Nat.add_div_right acc hpowi
      simp only [bitAt, hdiv, Nat.beq_refl, Bool.true_or]
      have h1 : (acc / 2 ^ i + 1) % 2 = 1 := by omega
      rw [h1]; rfl
    · rw [nat_beq_false_of_ne heq, Bool.false_or]
      by_cases hlt : i < v
      · have hsplit : 2 ^ v = 2 ^ i * (2 * 2 ^ (v - i - 1)) := by
          calc 2 ^ v = 2 ^ (i + (1 + (v - i - 1))) := congrArg (2 ^ ·) (by omega)
            _ = 2 ^ i * (2 * 2 ^ (v - i - 1)) := by rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
        have hdiv : (acc + 2 ^ v) / 2 ^ i = acc / 2 ^ i + 2 * 2 ^ (v - i - 1) := by
          rw [hsplit, Nat.mul_comm (2 ^ i), Nat.add_mul_div_right _ _ hpowi]
        simp only [bitAt, hdiv]
        have hmod : (acc / 2 ^ i + 2 * 2 ^ (v - i - 1)) % 2 = (acc / 2 ^ i) % 2 := by omega
        rw [hmod]
      · let d := i - v - 1
        have hpowd : 0 < 2 ^ d := Nat.pow_pos (by decide)
        have hsplit : 2 ^ i = 2 ^ v * (2 * 2 ^ d) := by
          calc 2 ^ i = 2 ^ (v + (1 + d)) := congrArg (2 ^ ·) (by omega)
            _ = 2 ^ v * (2 * 2 ^ d) := by rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
        let q := (acc / 2 ^ v) / 2
        let r := acc % 2 ^ v
        have hr : r < 2 ^ v := Nat.mod_lt acc hpowv
        have hacc_eq : acc = 2 ^ v * (2 * q) + r := by
          have h1 := Nat.div_add_mod acc (2 ^ v)
          have h2 : acc / 2 ^ v = 2 * q := by omega
          rw [h2] at h1; exact h1.symm
        let q' := q / 2 ^ d
        let r' := q % 2 ^ d
        have hr' : r' < 2 ^ d := Nat.mod_lt q hpowd
        have hq_eq : q = 2 ^ d * q' + r' := (Nat.div_add_mod q (2 ^ d)).symm
        have hacc2 : acc = 2 ^ i * q' + (2 ^ v * (2 * r') + r) := by
          rw [hacc_eq, hq_eq, hsplit]
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
        have hrem1 : 2 ^ v * (2 * r') + r < 2 ^ i := by
          rw [hsplit]
          have h1 : 2 * r' + 1 ≤ 2 * 2 ^ d := by omega
          have h2 := Nat.mul_le_mul_left (2 ^ v) h1
          rw [Nat.mul_add, Nat.mul_one] at h2
          omega
        have hrem2 : 2 ^ v * (2 * r' + 1) + r < 2 ^ i := by
          rw [hsplit]
          have h1 : 2 * r' + 2 ≤ 2 * 2 ^ d := by omega
          have h2 := Nat.mul_le_mul_left (2 ^ v) h1
          have h3 : 2 ^ v * (2 * r' + 2) = 2 ^ v * (2 * r' + 1) + 2 ^ v := by
            rw [show 2 * r' + 2 = (2 * r' + 1) + 1 from by omega, Nat.mul_add, Nat.mul_one]
          omega
        have hacc3 : acc + 2 ^ v = 2 ^ i * q' + (2 ^ v * (2 * r' + 1) + r) := by
          rw [hacc2, Nat.add_assoc]
          congr 1
          rw [Nat.mul_add, Nat.mul_one]
          omega
        have hd1 : acc / 2 ^ i = q' := by
          rw [hacc2, Nat.mul_add_div hpowi, Nat.div_eq_of_lt hrem1, Nat.add_zero]
        have hd2 : (acc + 2 ^ v) / 2 ^ i = q' := by
          rw [hacc3, Nat.mul_add_div hpowi, Nat.div_eq_of_lt hrem2, Nat.add_zero]
        simp only [bitAt, hd1, hd2]
  · simp only [↓reduceIte]
    by_cases heq : i = v
    · subst heq; simp [hbv]
    · rw [nat_beq_false_of_ne heq, Bool.false_or]

def maskAdj (M : SmallModel) (mask : Nat) (x y : Fin M.order) : Prop :=
  ∃ s : Fin M.order, bitAt mask s.val = true ∧ M.add x s = y

def maskAdjBool (M : SmallModel) (mask x y : Nat) : Bool :=
  bitAt mask (M.addNat y (modelNegNat M x))

theorem maskAdjBool_iff (M : SmallModel) (mask : Nat) (x y : Fin M.order) :
    maskAdjBool M mask x.val y.val = true ↔ maskAdj M mask x y := by
  unfold maskAdjBool maskAdj
  constructor
  · intro h
    refine ⟨⟨M.addNat y.val (modelNegNat M x.val), M.addNat_lt _ _⟩, h, ?_⟩
    exact Fin.ext (model_add_sub M x y)
  · rintro ⟨s, hs, hxy⟩
    have hv : M.addNat x.val s.val = y.val := congrArg Fin.val hxy
    rw [← hv, model_sub_add M x s]
    exact hs

def isInvClosedMask (M : SmallModel) (mask : Nat) : Bool :=
  Nat.blt mask (2 ^ M.order) &&
  !(bitAt mask 0) &&
  allLt M.order (fun x => Bool.beq (bitAt mask x) (bitAt mask (modelNegNat M x)))

def popcountAux (mask : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => popcountAux mask k + if bitAt mask k then 1 else 0

def stepReachInner (M : SmallModel) (mask x : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | s + 1, acc =>
    let acc' := if bitAt mask s then setBit acc (M.addNat x s) else acc
    stepReachInner M mask x s acc'

def stepReachOuter (M : SmallModel) (mask reach : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | x + 1, acc =>
    let acc' := if bitAt reach x then stepReachInner M mask x M.order acc else acc
    stepReachOuter M mask reach x acc'

def reachIter (M : SmallModel) (mask : Nat) : Nat → Nat → Nat
  | 0, r => r
  | k + 1, r =>
    let r' := stepReachOuter M mask r M.order r
    if Nat.beq r' r then r else reachIter M mask k r'

def isValidMask (M : SmallModel) (deg mask : Nat) : Bool :=
  Nat.beq (popcountAux mask M.order) deg &&
  Nat.beq (reachIter M mask M.order 1) (2 ^ M.order - 1)

def orbitChoice (M : SmallModel) : List Nat → Nat → Nat
  | [], _ => 0
  | r :: rs, bits =>
    let tail := orbitChoice M rs (bits / 2)
    if Nat.beq (bits % 2) 1 then setBit (setBit tail r) (modelNegNat M r) else tail

def packBits : List Nat → Nat → Nat
  | [], _ => 0
  | r :: rs, mask => (if bitAt mask r then 1 else 0) + 2 * packBits rs mask

theorem packBits_lt (rs : List Nat) (mask : Nat) : packBits rs mask < 2 ^ rs.length := by
  induction rs with
  | nil => exact Nat.zero_lt_one
  | cons r rs ih =>
    simp only [packBits, List.length_cons, Nat.pow_succ]
    cases bitAt mask r <;> simp <;> omega

private theorem bool_eq_of_beq {a b : Bool} (h : Bool.beq a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [Bool.beq]

private theorem bitAt_orbitChoice_packBits (M : SmallModel) (rs : List Nat) (mask : Nat) :
    ∀ i, bitAt (orbitChoice M rs (packBits rs mask)) i = true ↔
      ∃ r, r ∈ rs ∧ (i = r ∨ i = modelNegNat M r) ∧ bitAt mask r = true := by
  induction rs with
  | nil =>
    intro i; simp [orbitChoice, bitAt]
  | cons r rs ih =>
    intro i
    simp only [orbitChoice, packBits]
    by_cases htr : bitAt mask r = true
    · simp only [htr, ↓reduceIte]
      have hd : (1 + 2 * packBits rs mask) / 2 = packBits rs mask := by omega
      have hm : (1 + 2 * packBits rs mask) % 2 = 1 := by omega
      rw [hd, hm]
      simp only [Nat.beq_refl, ↓reduceIte, bitAt_setBit, Bool.or_eq_true, Nat.beq_eq, ih]
      constructor
      · rintro (h1 | h2 | ⟨r', hr', h3, h4⟩)
        · exact ⟨r, List.mem_cons_self, Or.inr h1, htr⟩
        · exact ⟨r, List.mem_cons_self, Or.inl h2, htr⟩
        · exact ⟨r', List.mem_cons_of_mem r hr', h3, h4⟩
      · rintro ⟨r', hr', h3, h4⟩
        rcases List.mem_cons.mp hr' with rfl | hmem
        · rcases h3 with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨r', hmem, h3, h4⟩)
    · have htrf : bitAt mask r = false := by cases hb : bitAt mask r <;> simp_all
      simp only [htrf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hd : (2 * packBits rs mask) / 2 = packBits rs mask := by omega
      have hm : (2 * packBits rs mask) % 2 = 0 := by omega
      rw [hd, hm]
      simp only [show Nat.beq 0 1 = false from rfl, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨r', hr', h3, h4⟩; exact ⟨r', List.mem_cons_of_mem r hr', h3, h4⟩
      · rintro ⟨r', hr', h3, h4⟩
        rcases List.mem_cons.mp hr' with rfl | hmem
        · exact False.elim (htr h4)
        · exact ⟨r', hmem, h3, h4⟩

theorem invClosed_eq_orbitChoice (M : SmallModel) (reps : List Nat)
    (hcover : allLt M.order (fun i => Nat.beq i 0 || reps.any (fun r => Nat.beq i r || Nat.beq i (modelNegNat M r))) = true)
    (hreps : reps.all (fun r => Nat.blt r M.order) = true)
    (mask : Nat) (hinv : isInvClosedMask M mask = true) :
    ∃ bits : Nat, bits < 2 ^ reps.length ∧
      mask = orbitChoice M reps bits := by
  refine ⟨packBits reps mask, packBits_lt reps mask, ?_⟩
  simp only [isInvClosedMask, Bool.and_eq_true, Bool.not_eq_true'] at hinv
  rcases hinv with ⟨⟨hlt, h0⟩, hsym⟩
  have hlt' : mask < 2 ^ M.order := Nat.blt_eq.mp hlt
  have hsym' := (allLt_iff M.order _).mp hsym
  have hcov' := (allLt_iff M.order _).mp hcover
  have hrep_lt : ∀ r, r ∈ reps → r < M.order := fun r hr =>
    Nat.blt_eq.mp (List.all_eq_true.mp hreps r hr)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← bitAt_eq_testBit, ← bitAt_eq_testBit]
  apply Bool.eq_iff_iff.mpr
  rw [bitAt_orbitChoice_packBits M reps mask i]
  constructor
  · intro hi
    have ilt : i < M.order := by
      by_cases h : i < M.order
      · exact h
      · have hge : 2 ^ M.order ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        have hfalse := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt' hge)
        rw [bitAt_eq_testBit, hfalse] at hi; contradiction
    have hc := hcov' i ilt
    simp only [Bool.or_eq_true, Nat.beq_eq, List.any_eq_true] at hc
    rcases hc with rfl | ⟨r, hr, hri | hrn⟩
    · rw [h0] at hi; contradiction
    · subst hri; exact ⟨i, hr, Or.inl rfl, hi⟩
    · refine ⟨r, hr, Or.inr hrn, ?_⟩
      have hs := bool_eq_of_beq (hsym' r (hrep_lt r hr))
      rw [← hrn] at hs
      exact hs.trans hi
  · rintro ⟨r, hr, rfl | rfl, hmr⟩
    · exact hmr
    · have hs := bool_eq_of_beq (hsym' r (hrep_lt r hr))
      exact hs.symm.trans hmr

def validModelAut (M : SmallModel) (f g : BTree Nat) : Bool :=
  let w := M.order
  allLt w (fun x => Nat.beq (g.get (f.get x % w) % w) x) &&
  allLt w (fun x => Nat.beq (f.get (g.get x % w) % w) x) &&
  Nat.beq (f.get 0 % w) 0 &&
  allLt w (fun x => allLt w (fun y =>
    Nat.beq (f.get (M.addNat x y) % w) (M.addNat (f.get x % w) (f.get y % w))))

def horMatchesMask (M : SmallModel) (hor : BTree Nat) (canonMask : Nat) : Bool :=
  allLt M.order (fun x => allLt M.order (fun y =>
    Bool.beq (maskAdjBool M canonMask x y) (horBoolT hor x y)))

def sexticBoolT (nbr : BTree Nat) (x y : Nat) : Bool :=
  Nat.beq (nbr.get (8 * x)) y || Nat.beq (nbr.get (8 * x + 1)) y ||
  Nat.beq (nbr.get (8 * x + 2)) y || Nat.beq (nbr.get (8 * x + 3)) y ||
  Nat.beq (nbr.get (8 * x + 4)) y || Nat.beq (nbr.get (8 * x + 5)) y

def sexticMatchesMask (M : SmallModel) (nbr : BTree Nat) (canonMask : Nat) : Bool :=
  allLt M.order (fun x => allLt M.order (fun y =>
    Bool.beq (maskAdjBool M canonMask x y) (sexticBoolT nbr x y)))

def maskMapsTo (M : SmallModel) (mask canonMask : Nat) (f : BTree Nat) : Bool :=
  allLt M.order (fun s => Bool.beq (bitAt mask s) (bitAt canonMask (f.get s % M.order)))

theorem transport_from_fibre_fast {M : SmallModel} {mask canonMask : Nat} {t : Fin M.order} {m : Nat}
    (hor : BTree Nat) (twOf : Fin M.order → BTree Nat) (f g : BTree Nat)
    (h_tw : ∀ t' : Fin M.order, allLt M.order (fun x => Nat.beq ((twOf t').get x % M.order) (M.addNat x t'.val)) = true)
    (h_aut : validModelAut M f g = true)
    (h_hor : horMatchesMask M hor canonMask = true)
    (h_map : maskMapsTo M mask canonMask f = true)
    (h_base : ∀ (t' : Fin M.order) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
      HasSimpleThreeDecomp (m' * M.order)
        (layeredAdj m' M.order M.order_pos (horAdjT M.order hor) (twistFnT M.order (twOf t') M.order_pos)))
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * M.order)
      (layeredAdj m M.order M.order_pos (maskAdj M mask) (fun x => M.add x t)) := by
  simp only [validModelAut, Bool.and_eq_true] at h_aut
  rcases h_aut with ⟨⟨⟨hfg, hgf⟩, hf0⟩, hhom⟩
  let σ := permOfTree M.order M.order_pos f
  let τ := permOfTree M.order M.order_pos g
  have hσ_bij : IsBijective σ := permOfTree_bij f g hfg hgf
  have hτ_bij : IsBijective τ := permOfTree_bij g f hgf hfg
  have hστ : ∀ x : Fin M.order, σ (τ x) = x := fun x =>
    Fin.ext (Nat.eq_of_beq_eq_true ((allLt_iff M.order _).mp hgf x.val x.isLt))
  have hτσ : ∀ x : Fin M.order, τ (σ x) = x := fun x =>
    Fin.ext (Nat.eq_of_beq_eq_true ((allLt_iff M.order _).mp hfg x.val x.isLt))
  have hσ0 : σ ⟨0, M.order_pos⟩ = ⟨0, M.order_pos⟩ := Fin.ext (Nat.eq_of_beq_eq_true hf0)
  have hσ_hom : ∀ x y : Fin M.order, σ (M.add x y) = M.add (σ x) (σ y) := fun x y =>
    Fin.ext (Nat.eq_of_beq_eq_true ((allLt_iff M.order _).mp ((allLt_iff M.order _).mp hhom x.val x.isLt) y.val y.isLt))
  have hτ_hom : ∀ x y : Fin M.order, τ (M.add x y) = M.add (τ x) (τ y) := fun x y =>
    hσ_bij.1 _ _ (by rw [hστ, hσ_hom, hστ, hστ])
  let t' := σ t
  have ht0 : t'.val = 0 ↔ t.val = 0 := by
    constructor
    · intro h
      exact congrArg Fin.val (hσ_bij.1 t ⟨0, M.order_pos⟩ ((Fin.ext h).trans hσ0.symm))
    · intro h
      have heq : t = ⟨0, M.order_pos⟩ := Fin.ext h
      rw [show t' = σ t from rfl, heq, hσ0]
  have hm' : if t'.val = 0 then 3 ≤ m else 2 ≤ m := by
    by_cases ht : t.val = 0
    · have ht' : t'.val = 0 := ht0.mpr ht
      simp [ht']; simpa [ht] using hm
    · have ht' : t'.val ≠ 0 := fun h => ht (ht0.mp h)
      simp [ht']; simpa [ht] using hm
  have hbase := h_base t' m hm'
  refine layeredAdj_transport_fibre τ hτ_bij ?_ ?_ hbase
  · intro x y
    have hhor_xy := bool_eq_of_beq ((allLt_iff M.order _).mp ((allLt_iff M.order _).mp h_hor x.val x.isLt) y.val y.isLt)
    have h1 : horBoolT hor x.val y.val = true ↔ horAdjT M.order hor x y := by
      simp only [horBoolT, horAdjT, Bool.or_eq_true, Nat.beq_eq, or_assoc]
    rw [← h1, ← hhor_xy, maskAdjBool_iff]
    constructor
    · rintro ⟨s, hs, hxs⟩
      refine ⟨τ s, ?_, by rw [← hτ_hom, hxs]⟩
      have hm_s := bool_eq_of_beq ((allLt_iff M.order _).mp h_map (τ s).val (τ s).isLt)
      have hss : f.get (τ s).val % M.order = s.val := congrArg Fin.val (hστ s)
      rw [hss] at hm_s
      rw [hm_s]; exact hs
    · rintro ⟨s, hs, hxs⟩
      refine ⟨σ s, ?_, by rw [← hστ x, ← hσ_hom, hxs, hστ y]⟩
      have hm_s := bool_eq_of_beq ((allLt_iff M.order _).mp h_map s.val s.isLt)
      change bitAt canonMask (f.get s.val % M.order) = true
      rw [← hm_s]; exact hs
  · intro x
    have htw := Nat.eq_of_beq_eq_true ((allLt_iff M.order _).mp (h_tw t') x.val x.isLt)
    have hstep : twistFnT M.order (twOf t') M.order_pos x = M.add x t' := Fin.ext htw
    rw [hstep, hτ_hom, hτσ]

theorem transport_from_sextic_fast {M : SmallModel} {mask canonMask : Nat}
    (nbr : BTree Nat) (f g : BTree Nat)
    (h_aut : validModelAut M f g = true)
    (h_nbr : sexticMatchesMask M nbr canonMask = true)
    (h_map : maskMapsTo M mask canonMask f = true)
    (h_base : HasSimpleThreeDecomp M.order (sexticAdjT M.order nbr)) :
    HasSimpleThreeDecomp M.order (maskAdj M mask) := by
  simp only [validModelAut, Bool.and_eq_true] at h_aut
  rcases h_aut with ⟨⟨⟨hfg, hgf⟩, _⟩, hhom⟩
  let σ := permOfTree M.order M.order_pos f
  let τ := permOfTree M.order M.order_pos g
  have hσ_bij : IsBijective σ := permOfTree_bij f g hfg hgf
  have hτ_bij : IsBijective τ := permOfTree_bij g f hgf hfg
  have hστ : ∀ x : Fin M.order, σ (τ x) = x := fun x =>
    Fin.ext (Nat.eq_of_beq_eq_true ((allLt_iff M.order _).mp hgf x.val x.isLt))
  have hσ_hom : ∀ x y : Fin M.order, σ (M.add x y) = M.add (σ x) (σ y) := fun x y =>
    Fin.ext (Nat.eq_of_beq_eq_true ((allLt_iff M.order _).mp ((allLt_iff M.order _).mp hhom x.val x.isLt) y.val y.isLt))
  have hτ_hom : ∀ x y : Fin M.order, τ (M.add x y) = M.add (τ x) (τ y) := fun x y =>
    hσ_bij.1 _ _ (by rw [hστ, hσ_hom, hστ, hστ])
  refine HasSimpleThreeDecomp.transport τ hτ_bij ?_ h_base
  intro x y
  have hnbr_xy := bool_eq_of_beq ((allLt_iff M.order _).mp ((allLt_iff M.order _).mp h_nbr x.val x.isLt) y.val y.isLt)
  have h1 : sexticBoolT nbr x.val y.val = true ↔ sexticAdjT M.order nbr x y := by
    simp only [sexticBoolT, sexticAdjT, Bool.or_eq_true, Nat.beq_eq, or_assoc]
  rw [← h1, ← hnbr_xy, maskAdjBool_iff]
  constructor
  · rintro ⟨s, hs, hxs⟩
    refine ⟨τ s, ?_, by rw [← hτ_hom, hxs]⟩
    have hm_s := bool_eq_of_beq ((allLt_iff M.order _).mp h_map (τ s).val (τ s).isLt)
    have hss : f.get (τ s).val % M.order = s.val := congrArg Fin.val (hστ s)
    rw [hss] at hm_s
    rw [hm_s]; exact hs
  · rintro ⟨s, hs, hxs⟩
    refine ⟨σ s, ?_, by rw [← hστ x, ← hσ_hom, hxs, hστ y]⟩
    have hm_s := bool_eq_of_beq ((allLt_iff M.order _).mp h_map s.val s.isLt)
    change bitAt canonMask (f.get s.val % M.order) = true
    rw [← hm_s]; exact hs

structure FastEntry where
  mask : Nat
  slot : Nat
  autId : Nat

def findFast (mask : Nat) : List FastEntry → Option FastEntry
  | [] => none
  | e :: es => if Nat.beq e.mask mask then some e else findFast mask es

theorem findFast_mem {mask : Nat} {es : List FastEntry} {e : FastEntry}
    (h : findFast mask es = some e) : e ∈ es ∧ e.mask = mask := by
  induction es with
  | nil => simp [findFast] at h
  | cons x xs ih =>
    simp only [findFast] at h
    cases hEq : Nat.beq x.mask mask
    · rw [hEq] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem x h1, h2⟩
    · rw [hEq] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, Nat.eq_of_beq_eq_true hEq⟩

theorem dispatch4_fast (M : SmallModel) (reps : List Nat)
    (horOf : Nat → BTree Nat) (twOf : Nat → Fin M.order → BTree Nat) (cmaskOf : Nat → Nat)
    (autF autG : Nat → BTree Nat)
    (entries : List FastEntry)
    (h_cov_orb : allLt M.order (fun i => Nat.beq i 0 || reps.any (fun r => Nat.beq i r || Nat.beq i (modelNegNat M r))) = true)
    (h_reps_lt : reps.all (fun r => Nat.blt r M.order) = true)
    (h_auts_ok : ∀ a, validModelAut M (autF a) (autG a) = true)
    (h_hor_ok : ∀ slot, horMatchesMask M (horOf slot) (cmaskOf slot) = true)
    (h_tab_ok : entries.all (fun e => maskMapsTo M e.mask (cmaskOf e.slot) (autF e.autId)) = true)
    (h_tab_cov : allLt (2 ^ reps.length) (fun bits =>
      let mask := orbitChoice M reps bits
      !(isValidMask M 4 mask) || (findFast mask entries).isSome) = true)
    (h_tw : ∀ slot (t' : Fin M.order), allLt M.order (fun x => Nat.beq ((twOf slot t').get x % M.order) (M.addNat x t'.val)) = true)
    (h_base : ∀ slot (t' : Fin M.order) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
      HasSimpleThreeDecomp (m' * M.order)
        (layeredAdj m' M.order M.order_pos (horAdjT M.order (horOf slot)) (twistFnT M.order (twOf slot t') M.order_pos)))
    (mask : Nat) (t : Fin M.order) (m : Nat)
    (h_inv : isInvClosedMask M mask = true)
    (h_val : isValidMask M 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * M.order)
      (layeredAdj m M.order M.order_pos (maskAdj M mask) (fun x => M.add x t)) := by
  obtain ⟨bits, hbits, hmask⟩ := invClosed_eq_orbitChoice M reps h_cov_orb h_reps_lt mask h_inv
  have hbit := (allLt_iff (2 ^ reps.length) _).mp h_tab_cov bits hbits
  dsimp only at hbit
  rw [← hmask, h_val] at hbit
  simp only [Bool.not_true, Bool.false_or] at hbit
  cases hfind : findFast mask entries with
  | none => rw [hfind] at hbit; simp at hbit
  | some e =>
    obtain ⟨hmem, heq⟩ := findFast_mem hfind
    have hok := List.all_eq_true.mp h_tab_ok e hmem
    rw [heq] at hok
    exact transport_from_fibre_fast (horOf e.slot) (twOf e.slot) (autF e.autId) (autG e.autId)
      (h_tw e.slot) (h_auts_ok e.autId) (h_hor_ok e.slot) hok (h_base e.slot) hm

theorem dispatch6_fast (M : SmallModel) (reps : List Nat)
    (nbrOf : Nat → BTree Nat) (cmaskOf : Nat → Nat)
    (autF autG : Nat → BTree Nat)
    (entries : List FastEntry)
    (h_cov_orb : allLt M.order (fun i => Nat.beq i 0 || reps.any (fun r => Nat.beq i r || Nat.beq i (modelNegNat M r))) = true)
    (h_reps_lt : reps.all (fun r => Nat.blt r M.order) = true)
    (h_auts_ok : ∀ a, validModelAut M (autF a) (autG a) = true)
    (h_nbr_ok : ∀ slot, sexticMatchesMask M (nbrOf slot) (cmaskOf slot) = true)
    (h_tab_ok : entries.all (fun e => maskMapsTo M e.mask (cmaskOf e.slot) (autF e.autId)) = true)
    (h_tab_cov : allLt (2 ^ reps.length) (fun bits =>
      let mask := orbitChoice M reps bits
      !(isValidMask M 6 mask) || (findFast mask entries).isSome) = true)
    (h_base : ∀ slot, HasSimpleThreeDecomp M.order (sexticAdjT M.order (nbrOf slot)))
    (mask : Nat)
    (h_inv : isInvClosedMask M mask = true)
    (h_val : isValidMask M 6 mask = true) :
    HasSimpleThreeDecomp M.order (maskAdj M mask) := by
  obtain ⟨bits, hbits, hmask⟩ := invClosed_eq_orbitChoice M reps h_cov_orb h_reps_lt mask h_inv
  have hbit := (allLt_iff (2 ^ reps.length) _).mp h_tab_cov bits hbits
  dsimp only at hbit
  rw [← hmask, h_val] at hbit
  simp only [Bool.not_true, Bool.false_or] at hbit
  cases hfind : findFast mask entries with
  | none => rw [hfind] at hbit; simp at hbit
  | some e =>
    obtain ⟨hmem, heq⟩ := findFast_mem hfind
    have hok := List.all_eq_true.mp h_tab_ok e hmem
    rw [heq] at hok
    exact transport_from_sextic_fast (nbrOf e.slot) (autF e.autId) (autG e.autId)
      (h_auts_ok e.autId) (h_nbr_ok e.slot) hok (h_base e.slot)

end SmallDispatch
end AlspachSixReg
