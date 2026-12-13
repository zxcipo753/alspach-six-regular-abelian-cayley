import AlspachSixReg.SmallFibreDispatchCore
import AlspachSixReg.SmallFibreSeeds0
import AlspachSixReg.SmallFibreSeeds1
import AlspachSixReg.SmallFibreSeeds2
import AlspachSixReg.SmallFibreSeeds3
import AlspachSixReg.SmallFibreSeeds4
import AlspachSixReg.SmallFibreSeeds5
import AlspachSixReg.SmallFibreSeeds6
import AlspachSixReg.SmallFibreSeeds7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace AlspachSixReg
namespace SmallDispatch

-- ==================== Model z5 (w=5, 1 auts, 1 fibres, 1 4-sets, 0 certs, 0 6-sets) ====================
private def reps_z5 : List Nat := [1, 2]
private def autF_z5 (_ : Nat) : BTree Nat := (.nd (.nd (.nd (.lf 0) (.lf 4)) (.lf 2)) (.nd (.lf 1) (.lf 3)))
private def autG_z5 (_ : Nat) : BTree Nat := (.nd (.nd (.nd (.lf 0) (.lf 4)) (.lf 2)) (.nd (.lf 1) (.lf 3)))
private theorem auts_ok_z5 : ∀ a, validModelAut .z5 (autF_z5 a) (autG_z5 a) = true := fun _ => by dsimp only [autF_z5, autG_z5]; rfl
private def horOf_z5 (_ : Nat) : BTree Nat := sfHor_0
private def twOf_z5 (_ : Nat) : Fin 5 → BTree Nat := sfTwOf_0
private def cmask4_z5 (_ : Nat) : Nat := 30
private theorem hor_ok_z5 : ∀ slot, horMatchesMask .z5 (horOf_z5 slot) (cmask4_z5 slot) = true := fun _ => by dsimp only [horOf_z5, cmask4_z5]; rfl
private theorem tw_ok_z5 : ∀ slot (t' : Fin 5), allLt 5 (fun x => Nat.beq ((twOf_z5 slot t').get x % 5) (SmallModel.z5.addNat x t'.val)) = true := by
  intro slot t'
  have ht : ∀ y : Fin 5, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by decide
  dsimp only [twOf_z5]; rcases ht t' with rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem base4_z5 : ∀ slot (t' : Fin 5) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
    HasSimpleThreeDecomp (m' * 5) (layeredAdj m' 5 SmallModel.z5.order_pos (horAdjT 5 (horOf_z5 slot)) (twistFnT 5 (twOf_z5 slot t') SmallModel.z5.order_pos)) := by
  intro slot t' m' hm'
  exact sfFibre_0_all t' m' hm'
private def entries4_z5 : List FastEntry := [⟨30, 0, 0⟩]
theorem dispatch4_z5 (mask : Nat) (t : Fin 5) (m : Nat)
    (h_inv : isInvClosedMask .z5 mask = true)
    (h_val : isValidMask .z5 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 5)
      (layeredAdj m 5 SmallModel.z5.order_pos (maskAdj .z5 mask) (fun x => SmallModel.z5.add x t)) :=
  dispatch4_fast .z5 reps_z5 horOf_z5 twOf_z5 cmask4_z5 autF_z5 autG_z5 entries4_z5 rfl rfl auts_ok_z5 hor_ok_z5 rfl rfl tw_ok_z5 base4_z5 mask t m h_inv h_val hm
theorem dispatch6_z5 (mask : Nat)
    (h_inv : isInvClosedMask .z5 mask = true)
    (h_val : isValidMask .z5 6 mask = true) :
    HasSimpleThreeDecomp SmallModel.z5.order (maskAdj .z5 mask) := by
  obtain ⟨bits, hbits, hmask⟩ := invClosed_eq_orbitChoice .z5 reps_z5 rfl rfl mask h_inv
  have hno : allLt (2 ^ reps_z5.length) (fun bits => !(isValidMask .z5 6 (orbitChoice .z5 reps_z5 bits))) = true := rfl
  have hb := (allLt_iff (2 ^ reps_z5.length) _).mp hno bits hbits
  rw [← hmask, h_val] at hb; simp at hb

-- ==================== Model z6 (w=6, 1 auts, 1 fibres, 1 4-sets, 0 certs, 0 6-sets) ====================
private def reps_z6 : List Nat := [1, 2, 3]
private def autF_z6 (_ : Nat) : BTree Nat := (.nd (.nd (.nd (.lf 0) (.lf 4)) (.lf 2)) (.nd (.nd (.lf 1) (.lf 5)) (.lf 3)))
private def autG_z6 (_ : Nat) : BTree Nat := (.nd (.nd (.nd (.lf 0) (.lf 4)) (.lf 2)) (.nd (.nd (.lf 1) (.lf 5)) (.lf 3)))
private theorem auts_ok_z6 : ∀ a, validModelAut .z6 (autF_z6 a) (autG_z6 a) = true := fun _ => by dsimp only [autF_z6, autG_z6]; rfl
private def horOf_z6 (_ : Nat) : BTree Nat := sfHor_1
private def twOf_z6 (_ : Nat) : Fin 6 → BTree Nat := sfTwOf_1
private def cmask4_z6 (_ : Nat) : Nat := 54
private theorem hor_ok_z6 : ∀ slot, horMatchesMask .z6 (horOf_z6 slot) (cmask4_z6 slot) = true := fun _ => by dsimp only [horOf_z6, cmask4_z6]; rfl
private theorem tw_ok_z6 : ∀ slot (t' : Fin 6), allLt 6 (fun x => Nat.beq ((twOf_z6 slot t').get x % 6) (SmallModel.z6.addNat x t'.val)) = true := by
  intro slot t'
  have ht : ∀ y : Fin 6, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by decide
  dsimp only [twOf_z6]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem base4_z6 : ∀ slot (t' : Fin 6) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
    HasSimpleThreeDecomp (m' * 6) (layeredAdj m' 6 SmallModel.z6.order_pos (horAdjT 6 (horOf_z6 slot)) (twistFnT 6 (twOf_z6 slot t') SmallModel.z6.order_pos)) := by
  intro slot t' m' hm'
  exact sfFibre_1_all t' m' hm'
private def entries4_z6 : List FastEntry := [⟨54, 0, 0⟩]
theorem dispatch4_z6 (mask : Nat) (t : Fin 6) (m : Nat)
    (h_inv : isInvClosedMask .z6 mask = true)
    (h_val : isValidMask .z6 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 6)
      (layeredAdj m 6 SmallModel.z6.order_pos (maskAdj .z6 mask) (fun x => SmallModel.z6.add x t)) :=
  dispatch4_fast .z6 reps_z6 horOf_z6 twOf_z6 cmask4_z6 autF_z6 autG_z6 entries4_z6 rfl rfl auts_ok_z6 hor_ok_z6 rfl rfl tw_ok_z6 base4_z6 mask t m h_inv h_val hm
theorem dispatch6_z6 (mask : Nat)
    (h_inv : isInvClosedMask .z6 mask = true)
    (h_val : isValidMask .z6 6 mask = true) :
    HasSimpleThreeDecomp SmallModel.z6.order (maskAdj .z6 mask) := by
  obtain ⟨bits, hbits, hmask⟩ := invClosed_eq_orbitChoice .z6 reps_z6 rfl rfl mask h_inv
  have hno : allLt (2 ^ reps_z6.length) (fun bits => !(isValidMask .z6 6 (orbitChoice .z6 reps_z6 bits))) = true := rfl
  have hb := (allLt_iff (2 ^ reps_z6.length) _).mp hno bits hbits
  rw [← hmask, h_val] at hb; simp at hb

-- ==================== Model z7 (w=7, 3 auts, 1 fibres, 3 4-sets, 1 certs, 1 6-sets) ====================
private def reps_z7 : List Nat := [1, 2, 3]
private def autF_z7 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.lf 0) (.lf 4)) (.nd (.lf 2) (.lf 6))) (.nd (.nd (.lf 1) (.lf 5)) (.lf 3)))
  | 1 => (.nd (.nd (.nd (.lf 0) (.lf 1)) (.nd (.lf 4) (.lf 5))) (.nd (.nd (.lf 2) (.lf 3)) (.lf 6)))
  | _ + 2 => (.nd (.nd (.nd (.lf 0) (.lf 5)) (.nd (.lf 6) (.lf 4))) (.nd (.nd (.lf 3) (.lf 1)) (.lf 2)))
private def autG_z7 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.lf 0) (.lf 4)) (.nd (.lf 2) (.lf 6))) (.nd (.nd (.lf 1) (.lf 5)) (.lf 3)))
  | 1 => (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 1) (.lf 3))) (.nd (.nd (.lf 4) (.lf 6)) (.lf 5)))
  | _ + 2 => (.nd (.nd (.nd (.lf 0) (.lf 6)) (.nd (.lf 3) (.lf 2))) (.nd (.nd (.lf 5) (.lf 4)) (.lf 1)))
private theorem auts_ok_z7 : ∀ a, validModelAut .z7 (autF_z7 a) (autG_z7 a) = true := by
  intro a; match a with
  | 0 => dsimp only [autF_z7, autG_z7]; rfl
  | 1 => dsimp only [autF_z7, autG_z7]; rfl
  | _ + 2 => dsimp only [autF_z7, autG_z7]; rfl
private def horOf_z7 (_ : Nat) : BTree Nat := sfHor_2
private def twOf_z7 (_ : Nat) : Fin 7 → BTree Nat := sfTwOf_2
private def cmask4_z7 (_ : Nat) : Nat := 102
private theorem hor_ok_z7 : ∀ slot, horMatchesMask .z7 (horOf_z7 slot) (cmask4_z7 slot) = true := fun _ => by dsimp only [horOf_z7, cmask4_z7]; rfl
private theorem tw_ok_z7 : ∀ slot (t' : Fin 7), allLt 7 (fun x => Nat.beq ((twOf_z7 slot t').get x % 7) (SmallModel.z7.addNat x t'.val)) = true := by
  intro slot t'
  have ht : ∀ y : Fin 7, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 := by decide
  dsimp only [twOf_z7]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem base4_z7 : ∀ slot (t' : Fin 7) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
    HasSimpleThreeDecomp (m' * 7) (layeredAdj m' 7 SmallModel.z7.order_pos (horAdjT 7 (horOf_z7 slot)) (twistFnT 7 (twOf_z7 slot t') SmallModel.z7.order_pos)) := by
  intro slot t' m' hm'
  exact sfFibre_2_all t' m' hm'
private def entries4_z7 : List FastEntry := [⟨102, 0, 0⟩, ⟨90, 0, 1⟩, ⟨60, 0, 2⟩]
theorem dispatch4_z7 (mask : Nat) (t : Fin 7) (m : Nat)
    (h_inv : isInvClosedMask .z7 mask = true)
    (h_val : isValidMask .z7 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 7)
      (layeredAdj m 7 SmallModel.z7.order_pos (maskAdj .z7 mask) (fun x => SmallModel.z7.add x t)) :=
  dispatch4_fast .z7 reps_z7 horOf_z7 twOf_z7 cmask4_z7 autF_z7 autG_z7 entries4_z7 rfl rfl auts_ok_z7 hor_ok_z7 rfl rfl tw_ok_z7 base4_z7 mask t m h_inv h_val hm
private def nbrOf_z7 (_ : Nat) : BTree Nat := soNbr_0
private def cmask6_z7 (_ : Nat) : Nat := 126
private theorem nbr_ok_z7 : ∀ slot, sexticMatchesMask .z7 (nbrOf_z7 slot) (cmask6_z7 slot) = true := fun _ => by dsimp only [nbrOf_z7, cmask6_z7]; rfl
private theorem base6_z7 : ∀ slot, HasSimpleThreeDecomp 7 (sexticAdjT 7 (nbrOf_z7 slot)) := by
  intro slot
  exact soDecomp_0
private def entries6_z7 : List FastEntry := [⟨126, 0, 0⟩]
theorem dispatch6_z7 (mask : Nat)
    (h_inv : isInvClosedMask .z7 mask = true)
    (h_val : isValidMask .z7 6 mask = true) :
    HasSimpleThreeDecomp SmallModel.z7.order (maskAdj .z7 mask) :=
  dispatch6_fast .z7 reps_z7 nbrOf_z7 cmask6_z7 autF_z7 autG_z7 entries6_z7 rfl rfl auts_ok_z7 nbr_ok_z7 rfl rfl base6_z7 mask h_inv h_val

-- ==================== Model c2c4 (w=8, 4 auts, 3 fibres, 7 4-sets, 2 certs, 3 6-sets) ====================
private def reps_c2c4 : List Nat := [1, 2, 3, 4, 5]
private def autF_c2c4 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.lf 0) (.lf 4)) (.nd (.lf 2) (.lf 6))) (.nd (.nd (.lf 1) (.lf 5)) (.nd (.lf 3) (.lf 7))))
  | 1 => (.nd (.nd (.nd (.lf 0) (.lf 4)) (.nd (.lf 3) (.lf 7))) (.nd (.nd (.lf 1) (.lf 5)) (.nd (.lf 2) (.lf 6))))
  | 2 => (.nd (.nd (.nd (.lf 0) (.lf 4)) (.nd (.lf 2) (.lf 6))) (.nd (.nd (.lf 5) (.lf 1)) (.nd (.lf 7) (.lf 3))))
  | _ + 3 => (.nd (.nd (.nd (.lf 0) (.lf 4)) (.nd (.lf 3) (.lf 7))) (.nd (.nd (.lf 5) (.lf 1)) (.nd (.lf 6) (.lf 2))))
private def autG_c2c4 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.lf 0) (.lf 4)) (.nd (.lf 2) (.lf 6))) (.nd (.nd (.lf 1) (.lf 5)) (.nd (.lf 3) (.lf 7))))
  | 1 => (.nd (.nd (.nd (.lf 0) (.lf 4)) (.nd (.lf 3) (.lf 7))) (.nd (.nd (.lf 1) (.lf 5)) (.nd (.lf 2) (.lf 6))))
  | 2 => (.nd (.nd (.nd (.lf 0) (.lf 4)) (.nd (.lf 2) (.lf 6))) (.nd (.nd (.lf 5) (.lf 1)) (.nd (.lf 7) (.lf 3))))
  | _ + 3 => (.nd (.nd (.nd (.lf 0) (.lf 4)) (.nd (.lf 7) (.lf 3))) (.nd (.nd (.lf 5) (.lf 1)) (.nd (.lf 2) (.lf 6))))
private theorem auts_ok_c2c4 : ∀ a, validModelAut .c2c4 (autF_c2c4 a) (autG_c2c4 a) = true := by
  intro a; match a with
  | 0 => dsimp only [autF_c2c4, autG_c2c4]; rfl
  | 1 => dsimp only [autF_c2c4, autG_c2c4]; rfl
  | 2 => dsimp only [autF_c2c4, autG_c2c4]; rfl
  | _ + 3 => dsimp only [autF_c2c4, autG_c2c4]; rfl
private def horOf_c2c4 : Nat → BTree Nat
  | 0 => sfHor_5
  | 1 => sfHor_6
  | _ + 2 => sfHor_7
private def twOf_c2c4 : Nat → Fin 8 → BTree Nat
  | 0 => sfTwOf_5
  | 1 => sfTwOf_6
  | _ + 2 => sfTwOf_7
private def cmask4_c2c4 : Nat → Nat
  | 0 => 204
  | 1 => 86
  | _ + 2 => 102
private theorem hor_ok_c2c4 : ∀ slot, horMatchesMask .c2c4 (horOf_c2c4 slot) (cmask4_c2c4 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [horOf_c2c4, cmask4_c2c4]; rfl
  | 1 => dsimp only [horOf_c2c4, cmask4_c2c4]; rfl
  | _ + 2 => dsimp only [horOf_c2c4, cmask4_c2c4]; rfl
private theorem tw_ok_c2c4 : ∀ slot (t' : Fin 8), allLt 8 (fun x => Nat.beq ((twOf_c2c4 slot t').get x % 8) (SmallModel.c2c4.addNat x t'.val)) = true := by
  intro slot t'
  have ht : ∀ y : Fin 8, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 := by decide
  match slot with
  | 0 => dsimp only [twOf_c2c4]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 1 => dsimp only [twOf_c2c4]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | _ + 2 => dsimp only [twOf_c2c4]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem base4_c2c4 : ∀ slot (t' : Fin 8) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
    HasSimpleThreeDecomp (m' * 8) (layeredAdj m' 8 SmallModel.c2c4.order_pos (horAdjT 8 (horOf_c2c4 slot)) (twistFnT 8 (twOf_c2c4 slot t') SmallModel.c2c4.order_pos)) := by
  intro slot t' m' hm'
  match slot with
  | 0 => exact sfFibre_5_all t' m' hm'
  | 1 => exact sfFibre_6_all t' m' hm'
  | _ + 2 => exact sfFibre_7_all t' m' hm'
private def entries4_c2c4 : List FastEntry := [⟨204, 0, 0⟩, ⟨86, 1, 0⟩, ⟨154, 1, 1⟩, ⟨102, 2, 0⟩, ⟨170, 2, 1⟩, ⟨116, 1, 2⟩, ⟨184, 1, 3⟩]
theorem dispatch4_c2c4 (mask : Nat) (t : Fin 8) (m : Nat)
    (h_inv : isInvClosedMask .c2c4 mask = true)
    (h_val : isValidMask .c2c4 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 8)
      (layeredAdj m 8 SmallModel.c2c4.order_pos (maskAdj .c2c4 mask) (fun x => SmallModel.c2c4.add x t)) :=
  dispatch4_fast .c2c4 reps_c2c4 horOf_c2c4 twOf_c2c4 cmask4_c2c4 autF_c2c4 autG_c2c4 entries4_c2c4 rfl rfl auts_ok_c2c4 hor_ok_c2c4 rfl rfl tw_ok_c2c4 base4_c2c4 mask t m h_inv h_val hm
private def nbrOf_c2c4 : Nat → BTree Nat
  | 0 => soNbr_2
  | _ + 1 => soNbr_3
private def cmask6_c2c4 : Nat → Nat
  | 0 => 222
  | _ + 1 => 238
private theorem nbr_ok_c2c4 : ∀ slot, sexticMatchesMask .c2c4 (nbrOf_c2c4 slot) (cmask6_c2c4 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [nbrOf_c2c4, cmask6_c2c4]; rfl
  | _ + 1 => dsimp only [nbrOf_c2c4, cmask6_c2c4]; rfl
private theorem base6_c2c4 : ∀ slot, HasSimpleThreeDecomp 8 (sexticAdjT 8 (nbrOf_c2c4 slot)) := by
  intro slot
  match slot with
  | 0 => exact soDecomp_2
  | _ + 1 => exact soDecomp_3
private def entries6_c2c4 : List FastEntry := [⟨222, 0, 0⟩, ⟨238, 1, 0⟩, ⟨252, 0, 2⟩]
theorem dispatch6_c2c4 (mask : Nat)
    (h_inv : isInvClosedMask .c2c4 mask = true)
    (h_val : isValidMask .c2c4 6 mask = true) :
    HasSimpleThreeDecomp SmallModel.c2c4.order (maskAdj .c2c4 mask) :=
  dispatch6_fast .c2c4 reps_c2c4 nbrOf_c2c4 cmask6_c2c4 autF_c2c4 autG_c2c4 entries6_c2c4 rfl rfl auts_ok_c2c4 nbr_ok_c2c4 rfl rfl base6_c2c4 mask h_inv h_val

-- ==================== Model z8 (w=8, 2 auts, 2 fibres, 3 4-sets, 1 certs, 1 6-sets) ====================
private def reps_z8 : List Nat := [1, 2, 3, 4]
private def autF_z8 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.lf 0) (.lf 4)) (.nd (.lf 2) (.lf 6))) (.nd (.nd (.lf 1) (.lf 5)) (.nd (.lf 3) (.lf 7))))
  | _ + 1 => (.nd (.nd (.nd (.lf 0) (.lf 4)) (.nd (.lf 6) (.lf 2))) (.nd (.nd (.lf 3) (.lf 7)) (.nd (.lf 1) (.lf 5))))
private def autG_z8 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.lf 0) (.lf 4)) (.nd (.lf 2) (.lf 6))) (.nd (.nd (.lf 1) (.lf 5)) (.nd (.lf 3) (.lf 7))))
  | _ + 1 => (.nd (.nd (.nd (.lf 0) (.lf 4)) (.nd (.lf 6) (.lf 2))) (.nd (.nd (.lf 3) (.lf 7)) (.nd (.lf 1) (.lf 5))))
private theorem auts_ok_z8 : ∀ a, validModelAut .z8 (autF_z8 a) (autG_z8 a) = true := by
  intro a; match a with
  | 0 => dsimp only [autF_z8, autG_z8]; rfl
  | _ + 1 => dsimp only [autF_z8, autG_z8]; rfl
private def horOf_z8 : Nat → BTree Nat
  | 0 => sfHor_8
  | _ + 1 => sfHor_9
private def twOf_z8 : Nat → Fin 8 → BTree Nat
  | 0 => sfTwOf_8
  | _ + 1 => sfTwOf_9
private def cmask4_z8 : Nat → Nat
  | 0 => 198
  | _ + 1 => 170
private theorem hor_ok_z8 : ∀ slot, horMatchesMask .z8 (horOf_z8 slot) (cmask4_z8 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [horOf_z8, cmask4_z8]; rfl
  | _ + 1 => dsimp only [horOf_z8, cmask4_z8]; rfl
private theorem tw_ok_z8 : ∀ slot (t' : Fin 8), allLt 8 (fun x => Nat.beq ((twOf_z8 slot t').get x % 8) (SmallModel.z8.addNat x t'.val)) = true := by
  intro slot t'
  have ht : ∀ y : Fin 8, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 := by decide
  match slot with
  | 0 => dsimp only [twOf_z8]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | _ + 1 => dsimp only [twOf_z8]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem base4_z8 : ∀ slot (t' : Fin 8) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
    HasSimpleThreeDecomp (m' * 8) (layeredAdj m' 8 SmallModel.z8.order_pos (horAdjT 8 (horOf_z8 slot)) (twistFnT 8 (twOf_z8 slot t') SmallModel.z8.order_pos)) := by
  intro slot t' m' hm'
  match slot with
  | 0 => exact sfFibre_8_all t' m' hm'
  | _ + 1 => exact sfFibre_9_all t' m' hm'
private def entries4_z8 : List FastEntry := [⟨198, 0, 0⟩, ⟨170, 1, 0⟩, ⟨108, 0, 1⟩]
theorem dispatch4_z8 (mask : Nat) (t : Fin 8) (m : Nat)
    (h_inv : isInvClosedMask .z8 mask = true)
    (h_val : isValidMask .z8 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 8)
      (layeredAdj m 8 SmallModel.z8.order_pos (maskAdj .z8 mask) (fun x => SmallModel.z8.add x t)) :=
  dispatch4_fast .z8 reps_z8 horOf_z8 twOf_z8 cmask4_z8 autF_z8 autG_z8 entries4_z8 rfl rfl auts_ok_z8 hor_ok_z8 rfl rfl tw_ok_z8 base4_z8 mask t m h_inv h_val hm
private def nbrOf_z8 (_ : Nat) : BTree Nat := soNbr_4
private def cmask6_z8 (_ : Nat) : Nat := 238
private theorem nbr_ok_z8 : ∀ slot, sexticMatchesMask .z8 (nbrOf_z8 slot) (cmask6_z8 slot) = true := fun _ => by dsimp only [nbrOf_z8, cmask6_z8]; rfl
private theorem base6_z8 : ∀ slot, HasSimpleThreeDecomp 8 (sexticAdjT 8 (nbrOf_z8 slot)) := by
  intro slot
  exact soDecomp_4
private def entries6_z8 : List FastEntry := [⟨238, 0, 0⟩]
theorem dispatch6_z8 (mask : Nat)
    (h_inv : isInvClosedMask .z8 mask = true)
    (h_val : isValidMask .z8 6 mask = true) :
    HasSimpleThreeDecomp SmallModel.z8.order (maskAdj .z8 mask) :=
  dispatch6_fast .z8 reps_z8 nbrOf_z8 cmask6_z8 autF_z8 autG_z8 entries6_z8 rfl rfl auts_ok_z8 nbr_ok_z8 rfl rfl base6_z8 mask h_inv h_val

-- ==================== Model c3c3 (w=9, 7 auts, 1 fibres, 6 4-sets, 1 certs, 4 6-sets) ====================
private def reps_c3c3 : List Nat := [1, 3, 4, 5]
private def autF_c3c3 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.lf 4)) (.nd (.lf 2) (.lf 6))) (.nd (.nd (.lf 1) (.lf 5)) (.nd (.lf 3) (.lf 7))))
  | 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 6)) (.lf 3)) (.nd (.lf 2) (.lf 7))) (.nd (.nd (.lf 1) (.lf 4)) (.nd (.lf 5) (.lf 8))))
  | 2 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 6)) (.lf 3)) (.nd (.lf 8) (.lf 1))) (.nd (.nd (.lf 4) (.lf 7)) (.nd (.lf 2) (.lf 5))))
  | 3 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 7)) (.lf 5)) (.nd (.lf 2) (.lf 8))) (.nd (.nd (.lf 1) (.lf 3)) (.nd (.lf 4) (.lf 6))))
  | 4 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 7)) (.lf 5)) (.nd (.lf 8) (.lf 2))) (.nd (.nd (.lf 4) (.lf 6)) (.nd (.lf 1) (.lf 3))))
  | 5 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 3)) (.lf 6)) (.nd (.lf 8) (.lf 7))) (.nd (.nd (.lf 4) (.lf 1)) (.nd (.lf 5) (.lf 2))))
  | _ + 6 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 6)) (.lf 3)) (.nd (.lf 7) (.lf 2))) (.nd (.nd (.lf 5) (.lf 8)) (.nd (.lf 1) (.lf 4))))
private def autG_c3c3 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.lf 4)) (.nd (.lf 2) (.lf 6))) (.nd (.nd (.lf 1) (.lf 5)) (.nd (.lf 3) (.lf 7))))
  | 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 7)) (.lf 5)) (.nd (.lf 2) (.lf 8))) (.nd (.nd (.lf 1) (.lf 3)) (.nd (.lf 4) (.lf 6))))
  | 2 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.lf 1)) (.nd (.lf 3) (.lf 8))) (.nd (.nd (.lf 6) (.lf 7)) (.nd (.lf 4) (.lf 5))))
  | 3 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 6)) (.lf 3)) (.nd (.lf 2) (.lf 7))) (.nd (.nd (.lf 1) (.lf 4)) (.nd (.lf 5) (.lf 8))))
  | 4 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.lf 1)) (.nd (.lf 6) (.lf 5))) (.nd (.nd (.lf 3) (.lf 4)) (.nd (.lf 7) (.lf 8))))
  | 5 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.lf 1)) (.nd (.lf 7) (.lf 4))) (.nd (.nd (.lf 5) (.lf 3)) (.nd (.lf 8) (.lf 6))))
  | _ + 6 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 5)) (.lf 7)) (.nd (.lf 6) (.lf 8))) (.nd (.nd (.lf 3) (.lf 1)) (.nd (.lf 4) (.lf 2))))
private theorem auts_ok_c3c3 : ∀ a, validModelAut .c3c3 (autF_c3c3 a) (autG_c3c3 a) = true := by
  intro a; match a with
  | 0 => dsimp only [autF_c3c3, autG_c3c3]; rfl
  | 1 => dsimp only [autF_c3c3, autG_c3c3]; rfl
  | 2 => dsimp only [autF_c3c3, autG_c3c3]; rfl
  | 3 => dsimp only [autF_c3c3, autG_c3c3]; rfl
  | 4 => dsimp only [autF_c3c3, autG_c3c3]; rfl
  | 5 => dsimp only [autF_c3c3, autG_c3c3]; rfl
  | _ + 6 => dsimp only [autF_c3c3, autG_c3c3]; rfl
private def horOf_c3c3 (_ : Nat) : BTree Nat := sfHor_10
private def twOf_c3c3 (_ : Nat) : Fin 9 → BTree Nat := sfTwOf_10
private def cmask4_c3c3 (_ : Nat) : Nat := 78
private theorem hor_ok_c3c3 : ∀ slot, horMatchesMask .c3c3 (horOf_c3c3 slot) (cmask4_c3c3 slot) = true := fun _ => by dsimp only [horOf_c3c3, cmask4_c3c3]; rfl
private theorem tw_ok_c3c3 : ∀ slot (t' : Fin 9), allLt 9 (fun x => Nat.beq ((twOf_c3c3 slot t').get x % 9) (SmallModel.c3c3.addNat x t'.val)) = true := by
  intro slot t'
  have ht : ∀ y : Fin 9, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 := by decide
  dsimp only [twOf_c3c3]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem base4_c3c3 : ∀ slot (t' : Fin 9) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
    HasSimpleThreeDecomp (m' * 9) (layeredAdj m' 9 SmallModel.c3c3.order_pos (horAdjT 9 (horOf_c3c3 slot)) (twistFnT 9 (twOf_c3c3 slot t') SmallModel.c3c3.order_pos)) := by
  intro slot t' m' hm'
  exact sfFibre_10_all t' m' hm'
private def entries4_c3c3 : List FastEntry := [⟨78, 0, 0⟩, ⟨278, 0, 1⟩, ⟨344, 0, 2⟩, ⟨166, 0, 3⟩, ⟨232, 0, 4⟩, ⟨432, 0, 5⟩]
theorem dispatch4_c3c3 (mask : Nat) (t : Fin 9) (m : Nat)
    (h_inv : isInvClosedMask .c3c3 mask = true)
    (h_val : isValidMask .c3c3 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 9)
      (layeredAdj m 9 SmallModel.c3c3.order_pos (maskAdj .c3c3 mask) (fun x => SmallModel.c3c3.add x t)) :=
  dispatch4_fast .c3c3 reps_c3c3 horOf_c3c3 twOf_c3c3 cmask4_c3c3 autF_c3c3 autG_c3c3 entries4_c3c3 rfl rfl auts_ok_c3c3 hor_ok_c3c3 rfl rfl tw_ok_c3c3 base4_c3c3 mask t m h_inv h_val hm
private def nbrOf_c3c3 (_ : Nat) : BTree Nat := soNbr_5
private def cmask6_c3c3 (_ : Nat) : Nat := 350
private theorem nbr_ok_c3c3 : ∀ slot, sexticMatchesMask .c3c3 (nbrOf_c3c3 slot) (cmask6_c3c3 slot) = true := fun _ => by dsimp only [nbrOf_c3c3, cmask6_c3c3]; rfl
private theorem base6_c3c3 : ∀ slot, HasSimpleThreeDecomp 9 (sexticAdjT 9 (nbrOf_c3c3 slot)) := by
  intro slot
  exact soDecomp_5
private def entries6_c3c3 : List FastEntry := [⟨350, 0, 0⟩, ⟨238, 0, 3⟩, ⟨438, 0, 1⟩, ⟨504, 0, 6⟩]
theorem dispatch6_c3c3 (mask : Nat)
    (h_inv : isInvClosedMask .c3c3 mask = true)
    (h_val : isValidMask .c3c3 6 mask = true) :
    HasSimpleThreeDecomp SmallModel.c3c3.order (maskAdj .c3c3 mask) :=
  dispatch6_fast .c3c3 reps_c3c3 nbrOf_c3c3 cmask6_c3c3 autF_c3c3 autG_c3c3 entries6_c3c3 rfl rfl auts_ok_c3c3 nbr_ok_c3c3 rfl rfl base6_c3c3 mask h_inv h_val

-- ==================== Model z9 (w=9, 3 auts, 2 fibres, 6 4-sets, 2 certs, 4 6-sets) ====================
private def reps_z9 : List Nat := [1, 2, 3, 4]
private def autF_z9 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.lf 4)) (.nd (.lf 2) (.lf 6))) (.nd (.nd (.lf 1) (.lf 5)) (.nd (.lf 3) (.lf 7))))
  | 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 5)) (.lf 7)) (.nd (.lf 8) (.lf 6))) (.nd (.nd (.lf 4) (.lf 2)) (.nd (.lf 3) (.lf 1))))
  | _ + 2 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 7)) (.lf 8)) (.nd (.lf 4) (.lf 3))) (.nd (.nd (.lf 2) (.lf 1)) (.nd (.lf 6) (.lf 5))))
private def autG_z9 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.lf 4)) (.nd (.lf 2) (.lf 6))) (.nd (.nd (.lf 1) (.lf 5)) (.nd (.lf 3) (.lf 7))))
  | 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.lf 1)) (.nd (.lf 5) (.lf 6))) (.nd (.nd (.lf 7) (.lf 8)) (.nd (.lf 3) (.lf 4))))
  | _ + 2 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 4)) (.lf 2)) (.nd (.lf 1) (.lf 3))) (.nd (.nd (.lf 5) (.lf 7)) (.nd (.lf 6) (.lf 8))))
private theorem auts_ok_z9 : ∀ a, validModelAut .z9 (autF_z9 a) (autG_z9 a) = true := by
  intro a; match a with
  | 0 => dsimp only [autF_z9, autG_z9]; rfl
  | 1 => dsimp only [autF_z9, autG_z9]; rfl
  | _ + 2 => dsimp only [autF_z9, autG_z9]; rfl
private def horOf_z9 : Nat → BTree Nat
  | 0 => sfHor_11
  | _ + 1 => sfHor_12
private def twOf_z9 : Nat → Fin 9 → BTree Nat
  | 0 => sfTwOf_11
  | _ + 1 => sfTwOf_12
private def cmask4_z9 : Nat → Nat
  | 0 => 390
  | _ + 1 => 330
private theorem hor_ok_z9 : ∀ slot, horMatchesMask .z9 (horOf_z9 slot) (cmask4_z9 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [horOf_z9, cmask4_z9]; rfl
  | _ + 1 => dsimp only [horOf_z9, cmask4_z9]; rfl
private theorem tw_ok_z9 : ∀ slot (t' : Fin 9), allLt 9 (fun x => Nat.beq ((twOf_z9 slot t').get x % 9) (SmallModel.z9.addNat x t'.val)) = true := by
  intro slot t'
  have ht : ∀ y : Fin 9, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 := by decide
  match slot with
  | 0 => dsimp only [twOf_z9]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | _ + 1 => dsimp only [twOf_z9]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem base4_z9 : ∀ slot (t' : Fin 9) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
    HasSimpleThreeDecomp (m' * 9) (layeredAdj m' 9 SmallModel.z9.order_pos (horAdjT 9 (horOf_z9 slot)) (twistFnT 9 (twOf_z9 slot t') SmallModel.z9.order_pos)) := by
  intro slot t' m' hm'
  match slot with
  | 0 => exact sfFibre_11_all t' m' hm'
  | _ + 1 => exact sfFibre_12_all t' m' hm'
private def entries4_z9 : List FastEntry := [⟨390, 0, 0⟩, ⟨330, 1, 0⟩, ⟨204, 1, 1⟩, ⟨306, 0, 2⟩, ⟨180, 0, 1⟩, ⟨120, 1, 2⟩]
theorem dispatch4_z9 (mask : Nat) (t : Fin 9) (m : Nat)
    (h_inv : isInvClosedMask .z9 mask = true)
    (h_val : isValidMask .z9 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 9)
      (layeredAdj m 9 SmallModel.z9.order_pos (maskAdj .z9 mask) (fun x => SmallModel.z9.add x t)) :=
  dispatch4_fast .z9 reps_z9 horOf_z9 twOf_z9 cmask4_z9 autF_z9 autG_z9 entries4_z9 rfl rfl auts_ok_z9 hor_ok_z9 rfl rfl tw_ok_z9 base4_z9 mask t m h_inv h_val hm
private def nbrOf_z9 : Nat → BTree Nat
  | 0 => soNbr_6
  | _ + 1 => soNbr_7
private def cmask6_z9 : Nat → Nat
  | 0 => 462
  | _ + 1 => 438
private theorem nbr_ok_z9 : ∀ slot, sexticMatchesMask .z9 (nbrOf_z9 slot) (cmask6_z9 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [nbrOf_z9, cmask6_z9]; rfl
  | _ + 1 => dsimp only [nbrOf_z9, cmask6_z9]; rfl
private theorem base6_z9 : ∀ slot, HasSimpleThreeDecomp 9 (sexticAdjT 9 (nbrOf_z9 slot)) := by
  intro slot
  match slot with
  | 0 => exact soDecomp_6
  | _ + 1 => exact soDecomp_7
private def entries6_z9 : List FastEntry := [⟨462, 0, 0⟩, ⟨438, 1, 0⟩, ⟨378, 0, 2⟩, ⟨252, 0, 1⟩]
theorem dispatch6_z9 (mask : Nat)
    (h_inv : isInvClosedMask .z9 mask = true)
    (h_val : isValidMask .z9 6 mask = true) :
    HasSimpleThreeDecomp SmallModel.z9.order (maskAdj .z9 mask) :=
  dispatch6_fast .z9 reps_z9 nbrOf_z9 cmask6_z9 autF_z9 autG_z9 entries6_z9 rfl rfl auts_ok_z9 nbr_ok_z9 rfl rfl base6_z9 mask h_inv h_val

-- ==================== Model z10 (w=10, 2 auts, 3 fibres, 5 4-sets, 2 certs, 4 6-sets) ====================
private def reps_z10 : List Nat := [1, 2, 3, 4, 5]
private def autF_z10 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.lf 4)) (.nd (.lf 2) (.lf 6))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.lf 5)) (.nd (.lf 3) (.lf 7))))
  | _ + 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 4)) (.lf 2)) (.nd (.lf 6) (.lf 8))) (.nd (.nd (.nd (.lf 3) (.lf 7)) (.lf 5)) (.nd (.lf 9) (.lf 1))))
private def autG_z10 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.lf 4)) (.nd (.lf 2) (.lf 6))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.lf 5)) (.nd (.lf 3) (.lf 7))))
  | _ + 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 6)) (.lf 8)) (.nd (.lf 4) (.lf 2))) (.nd (.nd (.nd (.lf 7) (.lf 3)) (.lf 5)) (.nd (.lf 1) (.lf 9))))
private theorem auts_ok_z10 : ∀ a, validModelAut .z10 (autF_z10 a) (autG_z10 a) = true := by
  intro a; match a with
  | 0 => dsimp only [autF_z10, autG_z10]; rfl
  | _ + 1 => dsimp only [autF_z10, autG_z10]; rfl
private def horOf_z10 : Nat → BTree Nat
  | 0 => sfHor_13
  | 1 => sfHor_14
  | _ + 2 => sfHor_15
private def twOf_z10 : Nat → Fin 10 → BTree Nat
  | 0 => sfTwOf_13
  | 1 => sfTwOf_14
  | _ + 2 => sfTwOf_15
private def cmask4_z10 : Nat → Nat
  | 0 => 774
  | 1 => 650
  | _ + 2 => 594
private theorem hor_ok_z10 : ∀ slot, horMatchesMask .z10 (horOf_z10 slot) (cmask4_z10 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [horOf_z10, cmask4_z10]; rfl
  | 1 => dsimp only [horOf_z10, cmask4_z10]; rfl
  | _ + 2 => dsimp only [horOf_z10, cmask4_z10]; rfl
private theorem tw_ok_z10 : ∀ slot (t' : Fin 10), allLt 10 (fun x => Nat.beq ((twOf_z10 slot t').get x % 10) (SmallModel.z10.addNat x t'.val)) = true := by
  intro slot t'
  have ht : ∀ y : Fin 10, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 := by decide
  match slot with
  | 0 => dsimp only [twOf_z10]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 1 => dsimp only [twOf_z10]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | _ + 2 => dsimp only [twOf_z10]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem base4_z10 : ∀ slot (t' : Fin 10) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
    HasSimpleThreeDecomp (m' * 10) (layeredAdj m' 10 SmallModel.z10.order_pos (horAdjT 10 (horOf_z10 slot)) (twistFnT 10 (twOf_z10 slot t') SmallModel.z10.order_pos)) := by
  intro slot t' m' hm'
  match slot with
  | 0 => exact sfFibre_13_all t' m' hm'
  | 1 => exact sfFibre_14_all t' m' hm'
  | _ + 2 => exact sfFibre_15_all t' m' hm'
private def entries4_z10 : List FastEntry := [⟨774, 0, 0⟩, ⟨650, 1, 0⟩, ⟨396, 2, 1⟩, ⟨594, 2, 0⟩, ⟨216, 0, 1⟩]
theorem dispatch4_z10 (mask : Nat) (t : Fin 10) (m : Nat)
    (h_inv : isInvClosedMask .z10 mask = true)
    (h_val : isValidMask .z10 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 10)
      (layeredAdj m 10 SmallModel.z10.order_pos (maskAdj .z10 mask) (fun x => SmallModel.z10.add x t)) :=
  dispatch4_fast .z10 reps_z10 horOf_z10 twOf_z10 cmask4_z10 autF_z10 autG_z10 entries4_z10 rfl rfl auts_ok_z10 hor_ok_z10 rfl rfl tw_ok_z10 base4_z10 mask t m h_inv h_val hm
private def nbrOf_z10 : Nat → BTree Nat
  | 0 => soNbr_8
  | _ + 1 => soNbr_9
private def cmask6_z10 : Nat → Nat
  | 0 => 910
  | _ + 1 => 854
private theorem nbr_ok_z10 : ∀ slot, sexticMatchesMask .z10 (nbrOf_z10 slot) (cmask6_z10 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [nbrOf_z10, cmask6_z10]; rfl
  | _ + 1 => dsimp only [nbrOf_z10, cmask6_z10]; rfl
private theorem base6_z10 : ∀ slot, HasSimpleThreeDecomp 10 (sexticAdjT 10 (nbrOf_z10 slot)) := by
  intro slot
  match slot with
  | 0 => exact soDecomp_8
  | _ + 1 => exact soDecomp_9
private def entries6_z10 : List FastEntry := [⟨910, 0, 0⟩, ⟨854, 1, 0⟩, ⟨730, 0, 1⟩, ⟨476, 1, 1⟩]
theorem dispatch6_z10 (mask : Nat)
    (h_inv : isInvClosedMask .z10 mask = true)
    (h_val : isValidMask .z10 6 mask = true) :
    HasSimpleThreeDecomp SmallModel.z10.order (maskAdj .z10 mask) :=
  dispatch6_fast .z10 reps_z10 nbrOf_z10 cmask6_z10 autF_z10 autG_z10 entries6_z10 rfl rfl auts_ok_z10 nbr_ok_z10 rfl rfl base6_z10 mask h_inv h_val

-- ==================== Model z11 (w=11, 5 auts, 2 fibres, 10 4-sets, 2 certs, 10 6-sets) ====================
private def reps_z11 : List Nat := [1, 2, 3, 4, 5]
private def autF_z11 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.lf 4)) (.nd (.nd (.lf 2) (.lf 10)) (.lf 6))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.lf 5)) (.nd (.lf 3) (.lf 7))))
  | 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.lf 5)) (.nd (.nd (.lf 8) (.lf 7)) (.lf 2))) (.nd (.nd (.nd (.lf 4) (.lf 3)) (.lf 9)) (.nd (.lf 1) (.lf 6))))
  | 2 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.lf 1)) (.nd (.nd (.lf 6) (.lf 8)) (.lf 7))) (.nd (.nd (.nd (.lf 3) (.lf 5)) (.lf 4)) (.nd (.lf 9) (.lf 10))))
  | 3 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 7)) (.lf 9)) (.nd (.nd (.lf 10) (.lf 6)) (.lf 8))) (.nd (.nd (.nd (.lf 5) (.lf 1)) (.lf 3)) (.nd (.lf 4) (.lf 2))))
  | _ + 4 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 5)) (.lf 8)) (.nd (.nd (.lf 4) (.lf 9)) (.lf 1))) (.nd (.nd (.nd (.lf 2) (.lf 7)) (.lf 10)) (.nd (.lf 6) (.lf 3))))
private def autG_z11 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.lf 4)) (.nd (.nd (.lf 2) (.lf 10)) (.lf 6))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.lf 5)) (.nd (.lf 3) (.lf 7))))
  | 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.lf 1)) (.nd (.nd (.lf 6) (.lf 8)) (.lf 7))) (.nd (.nd (.nd (.lf 3) (.lf 5)) (.lf 4)) (.nd (.lf 9) (.lf 10))))
  | 2 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.lf 5)) (.nd (.nd (.lf 8) (.lf 7)) (.lf 2))) (.nd (.nd (.nd (.lf 4) (.lf 3)) (.lf 9)) (.nd (.lf 1) (.lf 6))))
  | 3 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 6)) (.lf 3)) (.nd (.nd (.lf 7) (.lf 2)) (.lf 10))) (.nd (.nd (.nd (.lf 9) (.lf 4)) (.lf 1)) (.nd (.lf 5) (.lf 8))))
  | _ + 4 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 4)) (.lf 2)) (.nd (.nd (.lf 1) (.lf 5)) (.lf 3))) (.nd (.nd (.nd (.lf 6) (.lf 10)) (.lf 8)) (.nd (.lf 7) (.lf 9))))
private theorem auts_ok_z11 : ∀ a, validModelAut .z11 (autF_z11 a) (autG_z11 a) = true := by
  intro a; match a with
  | 0 => dsimp only [autF_z11, autG_z11]; rfl
  | 1 => dsimp only [autF_z11, autG_z11]; rfl
  | 2 => dsimp only [autF_z11, autG_z11]; rfl
  | 3 => dsimp only [autF_z11, autG_z11]; rfl
  | _ + 4 => dsimp only [autF_z11, autG_z11]; rfl
private def horOf_z11 : Nat → BTree Nat
  | 0 => sfHor_16
  | _ + 1 => sfHor_17
private def twOf_z11 : Nat → Fin 11 → BTree Nat
  | 0 => sfTwOf_16
  | _ + 1 => sfTwOf_17
private def cmask4_z11 : Nat → Nat
  | 0 => 1542
  | _ + 1 => 1290
private theorem hor_ok_z11 : ∀ slot, horMatchesMask .z11 (horOf_z11 slot) (cmask4_z11 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [horOf_z11, cmask4_z11]; rfl
  | _ + 1 => dsimp only [horOf_z11, cmask4_z11]; rfl
private theorem tw_ok_z11 : ∀ slot (t' : Fin 11), allLt 11 (fun x => Nat.beq ((twOf_z11 slot t').get x % 11) (SmallModel.z11.addNat x t'.val)) = true := by
  intro slot t'
  have ht : ∀ y : Fin 11, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 := by decide
  match slot with
  | 0 => dsimp only [twOf_z11]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | _ + 1 => dsimp only [twOf_z11]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem base4_z11 : ∀ slot (t' : Fin 11) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
    HasSimpleThreeDecomp (m' * 11) (layeredAdj m' 11 SmallModel.z11.order_pos (horAdjT 11 (horOf_z11 slot)) (twistFnT 11 (twOf_z11 slot t') SmallModel.z11.order_pos)) := by
  intro slot t' m' hm'
  match slot with
  | 0 => exact sfFibre_16_all t' m' hm'
  | _ + 1 => exact sfFibre_17_all t' m' hm'
private def entries4_z11 : List FastEntry := [⟨1542, 0, 0⟩, ⟨1290, 1, 0⟩, ⟨780, 1, 1⟩, ⟨1170, 1, 2⟩, ⟨660, 0, 3⟩, ⟨408, 0, 2⟩, ⟨1122, 0, 4⟩, ⟨612, 1, 3⟩, ⟨360, 0, 1⟩, ⟨240, 1, 4⟩]
theorem dispatch4_z11 (mask : Nat) (t : Fin 11) (m : Nat)
    (h_inv : isInvClosedMask .z11 mask = true)
    (h_val : isValidMask .z11 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 11)
      (layeredAdj m 11 SmallModel.z11.order_pos (maskAdj .z11 mask) (fun x => SmallModel.z11.add x t)) :=
  dispatch4_fast .z11 reps_z11 horOf_z11 twOf_z11 cmask4_z11 autF_z11 autG_z11 entries4_z11 rfl rfl auts_ok_z11 hor_ok_z11 rfl rfl tw_ok_z11 base4_z11 mask t m h_inv h_val hm
private def nbrOf_z11 : Nat → BTree Nat
  | 0 => soNbr_10
  | _ + 1 => soNbr_11
private def cmask6_z11 : Nat → Nat
  | 0 => 1806
  | _ + 1 => 1686
private theorem nbr_ok_z11 : ∀ slot, sexticMatchesMask .z11 (nbrOf_z11 slot) (cmask6_z11 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [nbrOf_z11, cmask6_z11]; rfl
  | _ + 1 => dsimp only [nbrOf_z11, cmask6_z11]; rfl
private theorem base6_z11 : ∀ slot, HasSimpleThreeDecomp 11 (sexticAdjT 11 (nbrOf_z11 slot)) := by
  intro slot
  match slot with
  | 0 => exact soDecomp_10
  | _ + 1 => exact soDecomp_11
private def entries6_z11 : List FastEntry := [⟨1806, 0, 0⟩, ⟨1686, 1, 0⟩, ⟨1434, 0, 2⟩, ⟨924, 1, 3⟩, ⟨1638, 1, 4⟩, ⟨1386, 1, 1⟩, ⟨876, 0, 1⟩, ⟨1266, 0, 4⟩, ⟨756, 0, 3⟩, ⟨504, 1, 2⟩]
theorem dispatch6_z11 (mask : Nat)
    (h_inv : isInvClosedMask .z11 mask = true)
    (h_val : isValidMask .z11 6 mask = true) :
    HasSimpleThreeDecomp SmallModel.z11.order (maskAdj .z11 mask) :=
  dispatch6_fast .z11 reps_z11 nbrOf_z11 cmask6_z11 autF_z11 autG_z11 entries6_z11 rfl rfl auts_ok_z11 nbr_ok_z11 rfl rfl base6_z11 mask h_inv h_val

-- ==================== Model c2c6 (w=12, 6 auts, 4 fibres, 15 4-sets, 6 certs, 22 6-sets) ====================
private def reps_c2c6 : List Nat := [1, 2, 3, 4, 5, 6, 7]
private def autF_c2c6 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.lf 4)) (.nd (.nd (.lf 2) (.lf 10)) (.lf 6))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.lf 5)) (.nd (.nd (.lf 3) (.lf 11)) (.lf 7))))
  | 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.lf 4)) (.nd (.nd (.lf 3) (.lf 11)) (.lf 7))) (.nd (.nd (.nd (.lf 6) (.lf 2)) (.lf 10)) (.nd (.nd (.lf 9) (.lf 5)) (.lf 1))))
  | 2 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 4)) (.lf 8)) (.nd (.nd (.lf 5) (.lf 9)) (.lf 1))) (.nd (.nd (.nd (.lf 6) (.lf 10)) (.lf 2)) (.nd (.nd (.lf 11) (.lf 3)) (.lf 7))))
  | 3 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.lf 4)) (.nd (.nd (.lf 3) (.lf 11)) (.lf 7))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.lf 5)) (.nd (.nd (.lf 2) (.lf 10)) (.lf 6))))
  | 4 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.lf 4)) (.nd (.nd (.lf 2) (.lf 10)) (.lf 6))) (.nd (.nd (.nd (.lf 7) (.lf 3)) (.lf 11)) (.nd (.nd (.lf 9) (.lf 5)) (.lf 1))))
  | _ + 5 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 4)) (.lf 8)) (.nd (.nd (.lf 5) (.lf 9)) (.lf 1))) (.nd (.nd (.nd (.lf 7) (.lf 11)) (.lf 3)) (.nd (.nd (.lf 10) (.lf 2)) (.lf 6))))
private def autG_c2c6 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.lf 4)) (.nd (.nd (.lf 2) (.lf 10)) (.lf 6))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.lf 5)) (.nd (.nd (.lf 3) (.lf 11)) (.lf 7))))
  | 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.lf 4)) (.nd (.nd (.lf 9) (.lf 5)) (.lf 1))) (.nd (.nd (.nd (.lf 7) (.lf 3)) (.lf 11)) (.nd (.nd (.lf 2) (.lf 10)) (.lf 6))))
  | 2 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 4)) (.lf 8)) (.nd (.nd (.lf 5) (.lf 9)) (.lf 1))) (.nd (.nd (.nd (.lf 6) (.lf 10)) (.lf 2)) (.nd (.nd (.lf 11) (.lf 3)) (.lf 7))))
  | 3 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.lf 4)) (.nd (.nd (.lf 3) (.lf 11)) (.lf 7))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.lf 5)) (.nd (.nd (.lf 2) (.lf 10)) (.lf 6))))
  | 4 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.lf 4)) (.nd (.nd (.lf 2) (.lf 10)) (.lf 6))) (.nd (.nd (.nd (.lf 7) (.lf 3)) (.lf 11)) (.nd (.nd (.lf 9) (.lf 5)) (.lf 1))))
  | _ + 5 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 4)) (.lf 8)) (.nd (.nd (.lf 11) (.lf 3)) (.lf 7))) (.nd (.nd (.nd (.lf 6) (.lf 10)) (.lf 2)) (.nd (.nd (.lf 5) (.lf 9)) (.lf 1))))
private theorem auts_ok_c2c6 : ∀ a, validModelAut .c2c6 (autF_c2c6 a) (autG_c2c6 a) = true := by
  intro a; match a with
  | 0 => dsimp only [autF_c2c6, autG_c2c6]; rfl
  | 1 => dsimp only [autF_c2c6, autG_c2c6]; rfl
  | 2 => dsimp only [autF_c2c6, autG_c2c6]; rfl
  | 3 => dsimp only [autF_c2c6, autG_c2c6]; rfl
  | 4 => dsimp only [autF_c2c6, autG_c2c6]; rfl
  | _ + 5 => dsimp only [autF_c2c6, autG_c2c6]; rfl
private def horOf_c2c6 : Nat → BTree Nat
  | 0 => sfHor_18
  | 1 => sfHor_19
  | 2 => sfHor_20
  | _ + 3 => sfHor_21
private def twOf_c2c6 : Nat → Fin 12 → BTree Nat
  | 0 => sfTwOf_18
  | 1 => sfTwOf_19
  | 2 => sfTwOf_20
  | _ + 3 => sfTwOf_21
private def cmask4_c2c6 : Nat → Nat
  | 0 => 3084
  | 1 => 1094
  | 2 => 2122
  | _ + 3 => 338
private theorem hor_ok_c2c6 : ∀ slot, horMatchesMask .c2c6 (horOf_c2c6 slot) (cmask4_c2c6 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [horOf_c2c6, cmask4_c2c6]; rfl
  | 1 => dsimp only [horOf_c2c6, cmask4_c2c6]; rfl
  | 2 => dsimp only [horOf_c2c6, cmask4_c2c6]; rfl
  | _ + 3 => dsimp only [horOf_c2c6, cmask4_c2c6]; rfl
private theorem tw_ok_c2c6 : ∀ slot (t' : Fin 12), allLt 12 (fun x => Nat.beq ((twOf_c2c6 slot t').get x % 12) (SmallModel.c2c6.addNat x t'.val)) = true := by
  intro slot t'
  have ht : ∀ y : Fin 12, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 := by decide
  match slot with
  | 0 => dsimp only [twOf_c2c6]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 1 => dsimp only [twOf_c2c6]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 2 => dsimp only [twOf_c2c6]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | _ + 3 => dsimp only [twOf_c2c6]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem base4_c2c6 : ∀ slot (t' : Fin 12) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
    HasSimpleThreeDecomp (m' * 12) (layeredAdj m' 12 SmallModel.c2c6.order_pos (horAdjT 12 (horOf_c2c6 slot)) (twistFnT 12 (twOf_c2c6 slot t') SmallModel.c2c6.order_pos)) := by
  intro slot t' m' hm'
  match slot with
  | 0 => exact sfFibre_18_all t' m' hm'
  | 1 => exact sfFibre_19_all t' m' hm'
  | 2 => exact sfFibre_20_all t' m' hm'
  | _ + 3 => exact sfFibre_21_all t' m' hm'
private def entries4_c2c6 : List FastEntry := [⟨3084, 0, 0⟩, ⟨1572, 0, 1⟩, ⟨2600, 0, 2⟩, ⟨1094, 1, 0⟩, ⟨2122, 2, 0⟩, ⟨338, 3, 0⟩, ⟨610, 1, 2⟩, ⟨1158, 2, 3⟩, ⟨2186, 1, 3⟩, ⟨402, 3, 3⟩, ⟨674, 1, 1⟩, ⟨1220, 1, 4⟩, ⟨2248, 1, 5⟩, ⟨464, 3, 4⟩, ⟨736, 2, 4⟩]
theorem dispatch4_c2c6 (mask : Nat) (t : Fin 12) (m : Nat)
    (h_inv : isInvClosedMask .c2c6 mask = true)
    (h_val : isValidMask .c2c6 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 12)
      (layeredAdj m 12 SmallModel.c2c6.order_pos (maskAdj .c2c6 mask) (fun x => SmallModel.c2c6.add x t)) :=
  dispatch4_fast .c2c6 reps_c2c6 horOf_c2c6 twOf_c2c6 cmask4_c2c6 autF_c2c6 autG_c2c6 entries4_c2c6 rfl rfl auts_ok_c2c6 hor_ok_c2c6 rfl rfl tw_ok_c2c6 base4_c2c6 mask t m h_inv h_val hm
private def nbrOf_c2c6 : Nat → BTree Nat
  | 0 => soNbr_12
  | 1 => soNbr_13
  | 2 => soNbr_14
  | 3 => soNbr_15
  | 4 => soNbr_16
  | _ + 5 => soNbr_17
private def cmask6_c2c6 : Nat → Nat
  | 0 => 3356
  | 1 => 3628
  | 2 => 3150
  | 3 => 1366
  | 4 => 1638
  | _ + 5 => 2394
private theorem nbr_ok_c2c6 : ∀ slot, sexticMatchesMask .c2c6 (nbrOf_c2c6 slot) (cmask6_c2c6 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [nbrOf_c2c6, cmask6_c2c6]; rfl
  | 1 => dsimp only [nbrOf_c2c6, cmask6_c2c6]; rfl
  | 2 => dsimp only [nbrOf_c2c6, cmask6_c2c6]; rfl
  | 3 => dsimp only [nbrOf_c2c6, cmask6_c2c6]; rfl
  | 4 => dsimp only [nbrOf_c2c6, cmask6_c2c6]; rfl
  | _ + 5 => dsimp only [nbrOf_c2c6, cmask6_c2c6]; rfl
private theorem base6_c2c6 : ∀ slot, HasSimpleThreeDecomp 12 (sexticAdjT 12 (nbrOf_c2c6 slot)) := by
  intro slot
  match slot with
  | 0 => exact soDecomp_12
  | 1 => exact soDecomp_13
  | 2 => exact soDecomp_14
  | 3 => exact soDecomp_15
  | 4 => exact soDecomp_16
  | _ + 5 => exact soDecomp_17
private def entries6_c2c6 : List FastEntry := [⟨3356, 0, 0⟩, ⟨3628, 1, 0⟩, ⟨1844, 0, 1⟩, ⟨2872, 0, 2⟩, ⟨3150, 2, 0⟩, ⟨1366, 3, 0⟩, ⟨2394, 5, 0⟩, ⟨1638, 4, 0⟩, ⟨2666, 2, 2⟩, ⟨882, 3, 2⟩, ⟨3214, 2, 3⟩, ⟨1430, 5, 3⟩, ⟨2458, 3, 3⟩, ⟨1702, 2, 1⟩, ⟨2730, 4, 3⟩, ⟨946, 3, 1⟩, ⟨3276, 4, 4⟩, ⟨1492, 3, 4⟩, ⟨2520, 3, 5⟩, ⟨1764, 2, 4⟩, ⟨2792, 2, 5⟩, ⟨1008, 5, 4⟩]
theorem dispatch6_c2c6 (mask : Nat)
    (h_inv : isInvClosedMask .c2c6 mask = true)
    (h_val : isValidMask .c2c6 6 mask = true) :
    HasSimpleThreeDecomp SmallModel.c2c6.order (maskAdj .c2c6 mask) :=
  dispatch6_fast .c2c6 reps_c2c6 nbrOf_c2c6 cmask6_c2c6 autF_c2c6 autG_c2c6 entries6_c2c6 rfl rfl auts_ok_c2c6 nbr_ok_c2c6 rfl rfl base6_c2c6 mask h_inv h_val

-- ==================== Model z12 (w=12, 2 auts, 6 fibres, 9 4-sets, 7 certs, 10 6-sets) ====================
private def reps_z12 : List Nat := [1, 2, 3, 4, 5, 6]
private def autF_z12 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.lf 4)) (.nd (.nd (.lf 2) (.lf 10)) (.lf 6))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.lf 5)) (.nd (.nd (.lf 3) (.lf 11)) (.lf 7))))
  | _ + 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 4)) (.lf 8)) (.nd (.nd (.lf 10) (.lf 2)) (.lf 6))) (.nd (.nd (.nd (.lf 5) (.lf 9)) (.lf 1)) (.nd (.nd (.lf 3) (.lf 7)) (.lf 11))))
private def autG_z12 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.lf 4)) (.nd (.nd (.lf 2) (.lf 10)) (.lf 6))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.lf 5)) (.nd (.nd (.lf 3) (.lf 11)) (.lf 7))))
  | _ + 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 4)) (.lf 8)) (.nd (.nd (.lf 10) (.lf 2)) (.lf 6))) (.nd (.nd (.nd (.lf 5) (.lf 9)) (.lf 1)) (.nd (.nd (.lf 3) (.lf 7)) (.lf 11))))
private theorem auts_ok_z12 : ∀ a, validModelAut .z12 (autF_z12 a) (autG_z12 a) = true := by
  intro a; match a with
  | 0 => dsimp only [autF_z12, autG_z12]; rfl
  | _ + 1 => dsimp only [autF_z12, autG_z12]; rfl
private def horOf_z12 : Nat → BTree Nat
  | 0 => sfHor_22
  | 1 => sfHor_23
  | 2 => sfHor_24
  | 3 => sfHor_25
  | 4 => sfHor_26
  | _ + 5 => sfHor_27
private def twOf_z12 : Nat → Fin 12 → BTree Nat
  | 0 => sfTwOf_22
  | 1 => sfTwOf_23
  | 2 => sfTwOf_24
  | 3 => sfTwOf_25
  | 4 => sfTwOf_26
  | _ + 5 => sfTwOf_27
private def cmask4_z12 : Nat → Nat
  | 0 => 3078
  | 1 => 2570
  | 2 => 2322
  | 3 => 2210
  | 4 => 1548
  | _ + 5 => 792
private theorem hor_ok_z12 : ∀ slot, horMatchesMask .z12 (horOf_z12 slot) (cmask4_z12 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [horOf_z12, cmask4_z12]; rfl
  | 1 => dsimp only [horOf_z12, cmask4_z12]; rfl
  | 2 => dsimp only [horOf_z12, cmask4_z12]; rfl
  | 3 => dsimp only [horOf_z12, cmask4_z12]; rfl
  | 4 => dsimp only [horOf_z12, cmask4_z12]; rfl
  | _ + 5 => dsimp only [horOf_z12, cmask4_z12]; rfl
private theorem tw_ok_z12 : ∀ slot (t' : Fin 12), allLt 12 (fun x => Nat.beq ((twOf_z12 slot t').get x % 12) (SmallModel.z12.addNat x t'.val)) = true := by
  intro slot t'
  have ht : ∀ y : Fin 12, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 := by decide
  match slot with
  | 0 => dsimp only [twOf_z12]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 1 => dsimp only [twOf_z12]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 2 => dsimp only [twOf_z12]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 3 => dsimp only [twOf_z12]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 4 => dsimp only [twOf_z12]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | _ + 5 => dsimp only [twOf_z12]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem base4_z12 : ∀ slot (t' : Fin 12) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
    HasSimpleThreeDecomp (m' * 12) (layeredAdj m' 12 SmallModel.z12.order_pos (horAdjT 12 (horOf_z12 slot)) (twistFnT 12 (twOf_z12 slot t') SmallModel.z12.order_pos)) := by
  intro slot t' m' hm'
  match slot with
  | 0 => exact sfFibre_22_all t' m' hm'
  | 1 => exact sfFibre_23_all t' m' hm'
  | 2 => exact sfFibre_24_all t' m' hm'
  | 3 => exact sfFibre_25_all t' m' hm'
  | 4 => exact sfFibre_26_all t' m' hm'
  | _ + 5 => exact sfFibre_27_all t' m' hm'
private def entries4_z12 : List FastEntry := [⟨3078, 0, 0⟩, ⟨2570, 1, 0⟩, ⟨1548, 4, 0⟩, ⟨2322, 2, 0⟩, ⟨792, 5, 0⟩, ⟨2210, 3, 0⟩, ⟨1188, 0, 1⟩, ⟨680, 1, 1⟩, ⟨432, 2, 1⟩]
theorem dispatch4_z12 (mask : Nat) (t : Fin 12) (m : Nat)
    (h_inv : isInvClosedMask .z12 mask = true)
    (h_val : isValidMask .z12 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 12)
      (layeredAdj m 12 SmallModel.z12.order_pos (maskAdj .z12 mask) (fun x => SmallModel.z12.add x t)) :=
  dispatch4_fast .z12 reps_z12 horOf_z12 twOf_z12 cmask4_z12 autF_z12 autG_z12 entries4_z12 rfl rfl auts_ok_z12 hor_ok_z12 rfl rfl tw_ok_z12 base4_z12 mask t m h_inv h_val hm
private def nbrOf_z12 : Nat → BTree Nat
  | 0 => soNbr_18
  | 1 => soNbr_19
  | 2 => soNbr_20
  | 3 => soNbr_21
  | 4 => soNbr_22
  | 5 => soNbr_23
  | _ + 6 => soNbr_24
private def cmask6_z12 : Nat → Nat
  | 0 => 3598
  | 1 => 3350
  | 2 => 3238
  | 3 => 2842
  | 4 => 2730
  | 5 => 2482
  | _ + 6 => 1820
private theorem nbr_ok_z12 : ∀ slot, sexticMatchesMask .z12 (nbrOf_z12 slot) (cmask6_z12 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [nbrOf_z12, cmask6_z12]; rfl
  | 1 => dsimp only [nbrOf_z12, cmask6_z12]; rfl
  | 2 => dsimp only [nbrOf_z12, cmask6_z12]; rfl
  | 3 => dsimp only [nbrOf_z12, cmask6_z12]; rfl
  | 4 => dsimp only [nbrOf_z12, cmask6_z12]; rfl
  | 5 => dsimp only [nbrOf_z12, cmask6_z12]; rfl
  | _ + 6 => dsimp only [nbrOf_z12, cmask6_z12]; rfl
private theorem base6_z12 : ∀ slot, HasSimpleThreeDecomp 12 (sexticAdjT 12 (nbrOf_z12 slot)) := by
  intro slot
  match slot with
  | 0 => exact soDecomp_18
  | 1 => exact soDecomp_19
  | 2 => exact soDecomp_20
  | 3 => exact soDecomp_21
  | 4 => exact soDecomp_22
  | 5 => exact soDecomp_23
  | _ + 6 => exact soDecomp_24
private def entries6_z12 : List FastEntry := [⟨3598, 0, 0⟩, ⟨3350, 1, 0⟩, ⟨2842, 3, 0⟩, ⟨1820, 6, 0⟩, ⟨3238, 2, 0⟩, ⟨2730, 4, 0⟩, ⟨1708, 0, 1⟩, ⟨2482, 5, 0⟩, ⟨1460, 1, 1⟩, ⟨952, 3, 1⟩]
theorem dispatch6_z12 (mask : Nat)
    (h_inv : isInvClosedMask .z12 mask = true)
    (h_val : isValidMask .z12 6 mask = true) :
    HasSimpleThreeDecomp SmallModel.z12.order (maskAdj .z12 mask) :=
  dispatch6_fast .z12 reps_z12 nbrOf_z12 cmask6_z12 autF_z12 autG_z12 entries6_z12 rfl rfl auts_ok_z12 nbr_ok_z12 rfl rfl base6_z12 mask h_inv h_val

-- ==================== Model z13 (w=13, 6 auts, 3 fibres, 15 4-sets, 4 certs, 20 6-sets) ====================
private def reps_z13 : List Nat := [1, 2, 3, 4, 5, 6]
private def autF_z13 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.lf 6))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.lf 5)) (.nd (.nd (.lf 3) (.lf 11)) (.lf 7))))
  | 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 6)) (.nd (.lf 3) (.lf 9))) (.nd (.nd (.lf 8) (.lf 1)) (.lf 11))) (.nd (.nd (.nd (.lf 4) (.lf 10)) (.lf 7)) (.nd (.nd (.lf 12) (.lf 5)) (.lf 2))))
  | 2 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 11)) (.nd (.lf 12) (.lf 10))) (.nd (.nd (.lf 6) (.lf 4)) (.lf 5))) (.nd (.nd (.nd (.lf 3) (.lf 1)) (.lf 2)) (.nd (.nd (.lf 9) (.lf 7)) (.lf 8))))
  | 3 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 9)) (.nd (.lf 11) (.lf 7))) (.nd (.nd (.lf 12) (.lf 8)) (.lf 10))) (.nd (.nd (.nd (.lf 6) (.lf 2)) (.lf 4)) (.nd (.nd (.lf 5) (.lf 1)) (.lf 3))))
  | 4 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 1)) (.nd (.lf 7) (.lf 8))) (.nd (.nd (.lf 10) (.lf 11)) (.lf 4))) (.nd (.nd (.nd (.lf 5) (.lf 6)) (.lf 12)) (.nd (.nd (.lf 2) (.lf 3)) (.lf 9))))
  | _ + 5 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 3)) (.nd (.lf 8) (.lf 11))) (.nd (.nd (.lf 4) (.lf 7)) (.lf 12))) (.nd (.nd (.nd (.lf 2) (.lf 5)) (.lf 10)) (.nd (.nd (.lf 6) (.lf 9)) (.lf 1))))
private def autG_z13 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.lf 6))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.lf 5)) (.nd (.nd (.lf 3) (.lf 11)) (.lf 7))))
  | 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 1) (.lf 3))) (.nd (.nd (.lf 7) (.lf 9)) (.lf 8))) (.nd (.nd (.nd (.lf 10) (.lf 12)) (.lf 11)) (.nd (.nd (.lf 4) (.lf 6)) (.lf 5))))
  | 2 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 7)) (.nd (.lf 10) (.lf 4))) (.nd (.nd (.lf 5) (.lf 12)) (.lf 2))) (.nd (.nd (.nd (.lf 9) (.lf 3)) (.lf 6)) (.nd (.nd (.lf 1) (.lf 8)) (.lf 11))))
  | 3 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 5) (.lf 2))) (.nd (.nd (.lf 9) (.lf 6)) (.lf 1))) (.nd (.nd (.nd (.lf 11) (.lf 8)) (.lf 3)) (.nd (.nd (.lf 7) (.lf 4)) (.lf 12))))
  | 4 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 12)) (.nd (.lf 6) (.lf 5))) (.nd (.nd (.lf 3) (.lf 2)) (.lf 9))) (.nd (.nd (.nd (.lf 8) (.lf 7)) (.lf 1)) (.nd (.nd (.lf 11) (.lf 10)) (.lf 4))))
  | _ + 5 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 4)) (.nd (.lf 2) (.lf 6))) (.nd (.nd (.lf 1) (.lf 5)) (.lf 3))) (.nd (.nd (.nd (.lf 7) (.lf 11)) (.lf 9)) (.nd (.nd (.lf 8) (.lf 12)) (.lf 10))))
private theorem auts_ok_z13 : ∀ a, validModelAut .z13 (autF_z13 a) (autG_z13 a) = true := by
  intro a; match a with
  | 0 => dsimp only [autF_z13, autG_z13]; rfl
  | 1 => dsimp only [autF_z13, autG_z13]; rfl
  | 2 => dsimp only [autF_z13, autG_z13]; rfl
  | 3 => dsimp only [autF_z13, autG_z13]; rfl
  | 4 => dsimp only [autF_z13, autG_z13]; rfl
  | _ + 5 => dsimp only [autF_z13, autG_z13]; rfl
private def horOf_z13 : Nat → BTree Nat
  | 0 => sfHor_28
  | 1 => sfHor_29
  | _ + 2 => sfHor_30
private def twOf_z13 : Nat → Fin 13 → BTree Nat
  | 0 => sfTwOf_28
  | 1 => sfTwOf_29
  | _ + 2 => sfTwOf_30
private def cmask4_z13 : Nat → Nat
  | 0 => 6150
  | 1 => 5130
  | _ + 2 => 4386
private theorem hor_ok_z13 : ∀ slot, horMatchesMask .z13 (horOf_z13 slot) (cmask4_z13 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [horOf_z13, cmask4_z13]; rfl
  | 1 => dsimp only [horOf_z13, cmask4_z13]; rfl
  | _ + 2 => dsimp only [horOf_z13, cmask4_z13]; rfl
private theorem tw_ok_z13 : ∀ slot (t' : Fin 13), allLt 13 (fun x => Nat.beq ((twOf_z13 slot t').get x % 13) (SmallModel.z13.addNat x t'.val)) = true := by
  intro slot t'
  have ht : ∀ y : Fin 13, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 := by decide
  match slot with
  | 0 => dsimp only [twOf_z13]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 1 => dsimp only [twOf_z13]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | _ + 2 => dsimp only [twOf_z13]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem base4_z13 : ∀ slot (t' : Fin 13) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
    HasSimpleThreeDecomp (m' * 13) (layeredAdj m' 13 SmallModel.z13.order_pos (horAdjT 13 (horOf_z13 slot)) (twistFnT 13 (twOf_z13 slot t') SmallModel.z13.order_pos)) := by
  intro slot t' m' hm'
  match slot with
  | 0 => exact sfFibre_28_all t' m' hm'
  | 1 => exact sfFibre_29_all t' m' hm'
  | _ + 2 => exact sfFibre_30_all t' m' hm'
private def entries4_z13 : List FastEntry := [⟨6150, 0, 0⟩, ⟨5130, 1, 0⟩, ⟨3084, 2, 1⟩, ⟨4626, 1, 2⟩, ⟨2580, 0, 3⟩, ⟨1560, 1, 1⟩, ⟨4386, 2, 0⟩, ⟨2340, 1, 4⟩, ⟨1320, 0, 4⟩, ⟨816, 0, 2⟩, ⟨4290, 0, 5⟩, ⟨2244, 1, 3⟩, ⟨1224, 0, 1⟩, ⟨720, 2, 5⟩, ⟨480, 1, 5⟩]
theorem dispatch4_z13 (mask : Nat) (t : Fin 13) (m : Nat)
    (h_inv : isInvClosedMask .z13 mask = true)
    (h_val : isValidMask .z13 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 13)
      (layeredAdj m 13 SmallModel.z13.order_pos (maskAdj .z13 mask) (fun x => SmallModel.z13.add x t)) :=
  dispatch4_fast .z13 reps_z13 horOf_z13 twOf_z13 cmask4_z13 autF_z13 autG_z13 entries4_z13 rfl rfl auts_ok_z13 hor_ok_z13 rfl rfl tw_ok_z13 base4_z13 mask t m h_inv h_val hm
private def nbrOf_z13 : Nat → BTree Nat
  | 0 => soNbr_25
  | 1 => soNbr_26
  | 2 => soNbr_27
  | _ + 3 => soNbr_28
private def cmask6_z13 : Nat → Nat
  | 0 => 7182
  | 1 => 6678
  | 2 => 6438
  | _ + 3 => 5658
private theorem nbr_ok_z13 : ∀ slot, sexticMatchesMask .z13 (nbrOf_z13 slot) (cmask6_z13 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [nbrOf_z13, cmask6_z13]; rfl
  | 1 => dsimp only [nbrOf_z13, cmask6_z13]; rfl
  | 2 => dsimp only [nbrOf_z13, cmask6_z13]; rfl
  | _ + 3 => dsimp only [nbrOf_z13, cmask6_z13]; rfl
private theorem base6_z13 : ∀ slot, HasSimpleThreeDecomp 13 (sexticAdjT 13 (nbrOf_z13 slot)) := by
  intro slot
  match slot with
  | 0 => exact soDecomp_25
  | 1 => exact soDecomp_26
  | 2 => exact soDecomp_27
  | _ + 3 => exact soDecomp_28
private def entries6_z13 : List FastEntry := [⟨7182, 0, 0⟩, ⟨6678, 1, 0⟩, ⟨5658, 3, 0⟩, ⟨3612, 2, 3⟩, ⟨6438, 2, 0⟩, ⟨5418, 2, 4⟩, ⟨3372, 0, 4⟩, ⟨4914, 0, 2⟩, ⟨2868, 1, 3⟩, ⟨1848, 1, 2⟩, ⟨6342, 1, 5⟩, ⟨5322, 1, 1⟩, ⟨3276, 2, 1⟩, ⟨4818, 2, 5⟩, ⟨2772, 0, 3⟩, ⟨1752, 0, 1⟩, ⟨4578, 0, 5⟩, ⟨2532, 3, 5⟩, ⟨1512, 1, 4⟩, ⟨1008, 2, 2⟩]
theorem dispatch6_z13 (mask : Nat)
    (h_inv : isInvClosedMask .z13 mask = true)
    (h_val : isValidMask .z13 6 mask = true) :
    HasSimpleThreeDecomp SmallModel.z13.order (maskAdj .z13 mask) :=
  dispatch6_fast .z13 reps_z13 nbrOf_z13 cmask6_z13 autF_z13 autG_z13 entries6_z13 rfl rfl auts_ok_z13 nbr_ok_z13 rfl rfl base6_z13 mask h_inv h_val

end SmallDispatch
end AlspachSixReg
