import AlspachSixReg.SmallFibreDispatchCore
import AlspachSixReg.SmallFibreSeeds2
import AlspachSixReg.SmallFibreSeeds3
import AlspachSixReg.SmallFibreSeeds4
import AlspachSixReg.SmallFibreSeeds5
import AlspachSixReg.SmallFibreSeeds6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace AlspachSixReg
namespace SmallDispatch

-- ==================== Model c2c8 (w=16, 8 auts, 4 fibres, 20 4-sets, 14 certs, 60 6-sets) ====================
private def reps_c2c8 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9]
private def autF_c2c8 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))))
  | 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))))
  | 2 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 6) (.lf 14)) (.nd (.lf 2) (.lf 10)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 15) (.lf 7)) (.nd (.lf 11) (.lf 3)))))
  | 3 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 6) (.lf 14)) (.nd (.lf 2) (.lf 10)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 7) (.lf 15)) (.nd (.lf 3) (.lf 11)))))
  | 4 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))))
  | 5 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 7) (.lf 15)) (.nd (.lf 3) (.lf 11)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 6) (.lf 14)) (.nd (.lf 2) (.lf 10)))))
  | 6 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 7) (.lf 15)) (.nd (.lf 3) (.lf 11)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 14) (.lf 6)) (.nd (.lf 10) (.lf 2)))))
  | _ + 7 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))))
private def autG_c2c8 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))))
  | 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))))
  | 2 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 6) (.lf 14)) (.nd (.lf 2) (.lf 10)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 15) (.lf 7)) (.nd (.lf 11) (.lf 3)))))
  | 3 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 6) (.lf 14)) (.nd (.lf 2) (.lf 10)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 7) (.lf 15)) (.nd (.lf 3) (.lf 11)))))
  | 4 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))))
  | 5 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 7) (.lf 15)) (.nd (.lf 3) (.lf 11)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 6) (.lf 14)) (.nd (.lf 2) (.lf 10)))))
  | 6 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 15) (.lf 7)) (.nd (.lf 11) (.lf 3)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 6) (.lf 14)) (.nd (.lf 2) (.lf 10)))))
  | _ + 7 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))))
private theorem auts_ok_c2c8 : ∀ a, validModelAut .c2c8 (autF_c2c8 a) (autG_c2c8 a) = true := by
  intro a; match a with
  | 0 => dsimp only [autF_c2c8, autG_c2c8]; rfl
  | 1 => dsimp only [autF_c2c8, autG_c2c8]; rfl
  | 2 => dsimp only [autF_c2c8, autG_c2c8]; rfl
  | 3 => dsimp only [autF_c2c8, autG_c2c8]; rfl
  | 4 => dsimp only [autF_c2c8, autG_c2c8]; rfl
  | 5 => dsimp only [autF_c2c8, autG_c2c8]; rfl
  | 6 => dsimp only [autF_c2c8, autG_c2c8]; rfl
  | _ + 7 => dsimp only [autF_c2c8, autG_c2c8]; rfl
private def horOf_c2c8 : Nat → BTree Nat
  | 0 => sfHor_43
  | 1 => sfHor_44
  | 2 => sfHor_45
  | _ + 3 => sfHor_46
private def twOf_c2c8 : Nat → Fin 16 → BTree Nat
  | 0 => sfTwOf_43
  | 1 => sfTwOf_44
  | 2 => sfTwOf_45
  | _ + 3 => sfTwOf_46
private def cmask4_c2c8 : Nat → Nat
  | 0 => 49164
  | 1 => 24612
  | 2 => 16646
  | _ + 3 => 16902
private theorem hor_ok_c2c8 : ∀ slot, horMatchesMask .c2c8 (horOf_c2c8 slot) (cmask4_c2c8 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [horOf_c2c8, cmask4_c2c8]; rfl
  | 1 => dsimp only [horOf_c2c8, cmask4_c2c8]; rfl
  | 2 => dsimp only [horOf_c2c8, cmask4_c2c8]; rfl
  | _ + 3 => dsimp only [horOf_c2c8, cmask4_c2c8]; rfl
private theorem tw_ok_c2c8 : ∀ slot (t' : Fin 16), allLt 16 (fun x => Nat.beq ((twOf_c2c8 slot t').get x % 16) (SmallModel.c2c8.addNat x t'.val)) = true := by
  intro slot t'
  have ht : ∀ y : Fin 16, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13 ∨ y = 14 ∨ y = 15 := by decide
  match slot with
  | 0 => dsimp only [twOf_c2c8]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 1 => dsimp only [twOf_c2c8]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 2 => dsimp only [twOf_c2c8]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | _ + 3 => dsimp only [twOf_c2c8]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem base4_c2c8 : ∀ slot (t' : Fin 16) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
    HasSimpleThreeDecomp (m' * 16) (layeredAdj m' 16 SmallModel.c2c8.order_pos (horAdjT 16 (horOf_c2c8 slot)) (twistFnT 16 (twOf_c2c8 slot t') SmallModel.c2c8.order_pos)) := by
  intro slot t' m' hm'
  match slot with
  | 0 => exact sfFibre_43_all t' m' hm'
  | 1 => exact sfFibre_44_all t' m' hm'
  | 2 => exact sfFibre_45_all t' m' hm'
  | _ + 3 => exact sfFibre_46_all t' m' hm'
private def entries4_c2c8 : List FastEntry := [⟨49164, 0, 0⟩, ⟨24612, 1, 0⟩, ⟨41000, 1, 1⟩, ⟨33864, 0, 2⟩, ⟨9312, 1, 3⟩, ⟨18564, 0, 4⟩, ⟨10400, 1, 5⟩, ⟨3264, 0, 3⟩, ⟨16646, 2, 0⟩, ⟨33034, 2, 1⟩, ⟨1346, 2, 3⟩, ⟨2434, 2, 5⟩, ⟨16902, 3, 0⟩, ⟨33290, 3, 1⟩, ⟨1602, 3, 3⟩, ⟨2690, 3, 5⟩, ⟨17156, 2, 4⟩, ⟨33544, 2, 6⟩, ⟨1856, 2, 2⟩, ⟨2944, 2, 7⟩]
theorem dispatch4_c2c8 (mask : Nat) (t : Fin 16) (m : Nat)
    (h_inv : isInvClosedMask .c2c8 mask = true)
    (h_val : isValidMask .c2c8 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 16)
      (layeredAdj m 16 SmallModel.c2c8.order_pos (maskAdj .c2c8 mask) (fun x => SmallModel.c2c8.add x t)) :=
  dispatch4_fast .c2c8 reps_c2c8 horOf_c2c8 twOf_c2c8 cmask4_c2c8 autF_c2c8 autG_c2c8 entries4_c2c8 rfl rfl auts_ok_c2c8 hor_ok_c2c8 rfl rfl tw_ok_c2c8 base4_c2c8 mask t m h_inv h_val hm
private def nbrOf_c2c8 : Nat → BTree Nat
  | 0 => soNbr_61
  | 1 => soNbr_62
  | 2 => soNbr_63
  | 3 => soNbr_64
  | 4 => soNbr_65
  | 5 => soNbr_66
  | 6 => soNbr_67
  | 7 => soNbr_68
  | 8 => soNbr_69
  | 9 => soNbr_70
  | 10 => soNbr_71
  | 11 => soNbr_72
  | 12 => soNbr_73
  | _ + 13 => soNbr_74
private def cmask6_c2c8 : Nat → Nat
  | 0 => 53276
  | 1 => 57388
  | 2 => 50252
  | 3 => 28724
  | 4 => 25700
  | 5 => 49422
  | 6 => 20758
  | 7 => 24870
  | 8 => 17734
  | 9 => 18822
  | 10 => 49678
  | 11 => 21014
  | 12 => 25126
  | _ + 13 => 17990
private theorem nbr_ok_c2c8 : ∀ slot, sexticMatchesMask .c2c8 (nbrOf_c2c8 slot) (cmask6_c2c8 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [nbrOf_c2c8, cmask6_c2c8]; rfl
  | 1 => dsimp only [nbrOf_c2c8, cmask6_c2c8]; rfl
  | 2 => dsimp only [nbrOf_c2c8, cmask6_c2c8]; rfl
  | 3 => dsimp only [nbrOf_c2c8, cmask6_c2c8]; rfl
  | 4 => dsimp only [nbrOf_c2c8, cmask6_c2c8]; rfl
  | 5 => dsimp only [nbrOf_c2c8, cmask6_c2c8]; rfl
  | 6 => dsimp only [nbrOf_c2c8, cmask6_c2c8]; rfl
  | 7 => dsimp only [nbrOf_c2c8, cmask6_c2c8]; rfl
  | 8 => dsimp only [nbrOf_c2c8, cmask6_c2c8]; rfl
  | 9 => dsimp only [nbrOf_c2c8, cmask6_c2c8]; rfl
  | 10 => dsimp only [nbrOf_c2c8, cmask6_c2c8]; rfl
  | 11 => dsimp only [nbrOf_c2c8, cmask6_c2c8]; rfl
  | 12 => dsimp only [nbrOf_c2c8, cmask6_c2c8]; rfl
  | _ + 13 => dsimp only [nbrOf_c2c8, cmask6_c2c8]; rfl
private theorem base6_c2c8 : ∀ slot, HasSimpleThreeDecomp 16 (sexticAdjT 16 (nbrOf_c2c8 slot)) := by
  intro slot
  match slot with
  | 0 => exact soDecomp_61
  | 1 => exact soDecomp_62
  | 2 => exact soDecomp_63
  | 3 => exact soDecomp_64
  | 4 => exact soDecomp_65
  | 5 => exact soDecomp_66
  | 6 => exact soDecomp_67
  | 7 => exact soDecomp_68
  | 8 => exact soDecomp_69
  | 9 => exact soDecomp_70
  | 10 => exact soDecomp_71
  | 11 => exact soDecomp_72
  | 12 => exact soDecomp_73
  | _ + 13 => exact soDecomp_74
private def entries6_c2c8 : List FastEntry := [⟨53276, 0, 0⟩, ⟨57388, 1, 0⟩, ⟨28724, 3, 0⟩, ⟨45112, 3, 1⟩, ⟨50252, 2, 0⟩, ⟨37976, 0, 2⟩, ⟨25700, 4, 0⟩, ⟨42088, 1, 2⟩, ⟨13424, 3, 3⟩, ⟨51340, 2, 1⟩, ⟨22676, 0, 4⟩, ⟨26788, 1, 4⟩, ⟨43176, 4, 1⟩, ⟨14512, 3, 5⟩, ⟨19652, 2, 3⟩, ⟨36040, 2, 5⟩, ⟨7376, 0, 3⟩, ⟨11488, 1, 3⟩, ⟨49422, 5, 0⟩, ⟨20758, 6, 0⟩, ⟨37146, 6, 1⟩, ⟨24870, 7, 0⟩, ⟨41258, 7, 1⟩, ⟨17734, 8, 0⟩, ⟨34122, 9, 1⟩, ⟨5458, 6, 3⟩, ⟨9570, 7, 3⟩, ⟨18822, 9, 0⟩, ⟨35210, 8, 1⟩, ⟨6546, 6, 5⟩, ⟨10658, 7, 5⟩, ⟨3522, 5, 3⟩, ⟨49678, 10, 0⟩, ⟨21014, 11, 0⟩, ⟨37402, 11, 1⟩, ⟨25126, 12, 0⟩, ⟨41514, 12, 1⟩, ⟨17990, 13, 0⟩, ⟨34378, 10, 2⟩, ⟨5714, 11, 3⟩, ⟨9826, 12, 3⟩, ⟨19078, 10, 4⟩, ⟨35466, 13, 1⟩, ⟨6802, 11, 5⟩, ⟨10914, 12, 5⟩, ⟨3778, 10, 3⟩, ⟨49932, 9, 4⟩, ⟨21268, 6, 4⟩, ⟨37656, 6, 6⟩, ⟨25380, 7, 4⟩, ⟨41768, 7, 6⟩, ⟨18244, 8, 4⟩, ⟨34632, 5, 2⟩, ⟨5968, 6, 2⟩, ⟨10080, 7, 2⟩, ⟨19332, 5, 4⟩, ⟨35720, 8, 7⟩, ⟨7056, 6, 7⟩, ⟨11168, 7, 7⟩, ⟨4032, 9, 7⟩]
theorem dispatch6_c2c8 (mask : Nat)
    (h_inv : isInvClosedMask .c2c8 mask = true)
    (h_val : isValidMask .c2c8 6 mask = true) :
    HasSimpleThreeDecomp SmallModel.c2c8.order (maskAdj .c2c8 mask) :=
  dispatch6_fast .c2c8 reps_c2c8 nbrOf_c2c8 cmask6_c2c8 autF_c2c8 autG_c2c8 entries6_c2c8 rfl rfl auts_ok_c2c8 nbr_ok_c2c8 rfl rfl base6_c2c8 mask h_inv h_val

-- ==================== Model c4c4 (w=16, 33 auts, 1 fibres, 12 4-sets, 4 certs, 56 6-sets) ====================
private def reps_c4c4 : List Nat := [1, 2, 4, 5, 6, 7, 8, 9, 10]
private def autF_c4c4 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))))
  | 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 7) (.lf 13))) (.nd (.nd (.lf 2) (.lf 8)) (.nd (.lf 5) (.lf 15)))) (.nd (.nd (.nd (.lf 1) (.lf 11)) (.nd (.lf 4) (.lf 14))) (.nd (.nd (.lf 3) (.lf 9)) (.nd (.lf 6) (.lf 12)))))
  | 2 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 3) (.lf 1))) (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 9) (.lf 11)))) (.nd (.nd (.nd (.lf 5) (.lf 7)) (.nd (.lf 4) (.lf 6))) (.nd (.nd (.lf 15) (.lf 13)) (.nd (.lf 14) (.lf 12)))))
  | 3 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13)))))
  | 4 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 11) (.lf 9))) (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 1) (.lf 3)))) (.nd (.nd (.nd (.lf 5) (.lf 7)) (.nd (.lf 12) (.lf 14))) (.nd (.nd (.lf 15) (.lf 13)) (.nd (.lf 6) (.lf 4)))))
  | 5 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 5) (.lf 13)) (.nd (.lf 1) (.lf 9))) (.nd (.nd (.lf 15) (.lf 7)) (.nd (.lf 11) (.lf 3)))))
  | 6 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 5) (.lf 15))) (.nd (.nd (.lf 2) (.lf 8)) (.nd (.lf 7) (.lf 13)))) (.nd (.nd (.nd (.lf 1) (.lf 11)) (.nd (.lf 6) (.lf 12))) (.nd (.nd (.lf 3) (.lf 9)) (.nd (.lf 4) (.lf 14)))))
  | 7 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 1) (.lf 3))) (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 11) (.lf 9)))) (.nd (.nd (.nd (.lf 5) (.lf 7)) (.nd (.lf 6) (.lf 4))) (.nd (.nd (.lf 15) (.lf 13)) (.nd (.lf 12) (.lf 14)))))
  | 8 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 12) (.lf 4)))) (.nd (.nd (.nd (.lf 5) (.lf 13)) (.nd (.lf 11) (.lf 3))) (.nd (.nd (.lf 15) (.lf 7)) (.nd (.lf 1) (.lf 9)))))
  | 9 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 5) (.lf 13)) (.nd (.lf 9) (.lf 1))) (.nd (.nd (.lf 15) (.lf 7)) (.nd (.lf 3) (.lf 11)))))
  | 10 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 9) (.lf 11))) (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 3) (.lf 1)))) (.nd (.nd (.nd (.lf 5) (.lf 7)) (.nd (.lf 14) (.lf 12))) (.nd (.nd (.lf 15) (.lf 13)) (.nd (.lf 4) (.lf 6)))))
  | 11 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 1) (.lf 3))) (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 9) (.lf 11)))) (.nd (.nd (.nd (.lf 4) (.lf 6)) (.nd (.lf 5) (.lf 7))) (.nd (.nd (.lf 12) (.lf 14)) (.nd (.lf 13) (.lf 15)))))
  | 12 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 11) (.lf 9))) (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 3) (.lf 1)))) (.nd (.nd (.nd (.lf 4) (.lf 6)) (.nd (.lf 15) (.lf 13))) (.nd (.nd (.lf 12) (.lf 14)) (.nd (.lf 7) (.lf 5)))))
  | 13 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 3) (.lf 1))) (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 11) (.lf 9)))) (.nd (.nd (.nd (.lf 4) (.lf 6)) (.nd (.lf 7) (.lf 5))) (.nd (.nd (.lf 12) (.lf 14)) (.nd (.lf 15) (.lf 13)))))
  | 14 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 9) (.lf 11))) (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 1) (.lf 3)))) (.nd (.nd (.nd (.lf 4) (.lf 6)) (.nd (.lf 13) (.lf 15))) (.nd (.nd (.lf 12) (.lf 14)) (.nd (.lf 5) (.lf 7)))))
  | 15 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 1) (.lf 3))) (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 9) (.lf 11)))) (.nd (.nd (.nd (.lf 6) (.lf 4)) (.nd (.lf 7) (.lf 5))) (.nd (.nd (.lf 14) (.lf 12)) (.nd (.lf 15) (.lf 13)))))
  | 16 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 13) (.lf 7))) (.nd (.nd (.lf 8) (.lf 2)) (.nd (.lf 5) (.lf 15)))) (.nd (.nd (.nd (.lf 6) (.lf 12)) (.nd (.lf 3) (.lf 9))) (.nd (.nd (.lf 14) (.lf 4)) (.nd (.lf 11) (.lf 1)))))
  | 17 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 13) (.lf 7))) (.nd (.nd (.lf 8) (.lf 2)) (.nd (.lf 5) (.lf 15)))) (.nd (.nd (.nd (.lf 4) (.lf 14)) (.nd (.lf 1) (.lf 11))) (.nd (.nd (.lf 12) (.lf 6)) (.nd (.lf 9) (.lf 3)))))
  | 18 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 3) (.lf 1))) (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 11) (.lf 9)))) (.nd (.nd (.nd (.lf 6) (.lf 4)) (.nd (.lf 5) (.lf 7))) (.nd (.nd (.lf 14) (.lf 12)) (.nd (.lf 13) (.lf 15)))))
  | 19 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 9) (.lf 11))) (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 1) (.lf 3)))) (.nd (.nd (.nd (.lf 6) (.lf 4)) (.nd (.lf 15) (.lf 13))) (.nd (.nd (.lf 14) (.lf 12)) (.nd (.lf 7) (.lf 5)))))
  | 20 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))))
  | 21 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 5) (.lf 15))) (.nd (.nd (.lf 8) (.lf 2)) (.nd (.lf 13) (.lf 7)))) (.nd (.nd (.nd (.lf 6) (.lf 12)) (.nd (.lf 11) (.lf 1))) (.nd (.nd (.lf 14) (.lf 4)) (.nd (.lf 3) (.lf 9)))))
  | 22 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 5) (.lf 15))) (.nd (.nd (.lf 8) (.lf 2)) (.nd (.lf 13) (.lf 7)))) (.nd (.nd (.nd (.lf 4) (.lf 14)) (.nd (.lf 9) (.lf 3))) (.nd (.nd (.lf 12) (.lf 6)) (.nd (.lf 1) (.lf 11)))))
  | 23 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 5) (.lf 15))) (.nd (.nd (.lf 2) (.lf 8)) (.nd (.lf 7) (.lf 13)))) (.nd (.nd (.nd (.lf 9) (.lf 3)) (.nd (.lf 14) (.lf 4))) (.nd (.nd (.lf 11) (.lf 1)) (.nd (.lf 12) (.lf 6)))))
  | 24 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 7) (.lf 13))) (.nd (.nd (.lf 8) (.lf 2)) (.nd (.lf 15) (.lf 5)))) (.nd (.nd (.nd (.lf 6) (.lf 12)) (.nd (.lf 9) (.lf 3))) (.nd (.nd (.lf 14) (.lf 4)) (.nd (.lf 1) (.lf 11)))))
  | 25 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5)))))
  | 26 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 15) (.lf 5))) (.nd (.nd (.lf 8) (.lf 2)) (.nd (.lf 7) (.lf 13)))) (.nd (.nd (.nd (.lf 4) (.lf 14)) (.nd (.lf 3) (.lf 9))) (.nd (.nd (.lf 12) (.lf 6)) (.nd (.lf 11) (.lf 1)))))
  | 27 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 7) (.lf 13))) (.nd (.nd (.lf 8) (.lf 2)) (.nd (.lf 15) (.lf 5)))) (.nd (.nd (.nd (.lf 4) (.lf 14)) (.nd (.lf 11) (.lf 1))) (.nd (.nd (.lf 12) (.lf 6)) (.nd (.lf 3) (.lf 9)))))
  | 28 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 7) (.lf 13))) (.nd (.nd (.lf 2) (.lf 8)) (.nd (.lf 5) (.lf 15)))) (.nd (.nd (.nd (.lf 9) (.lf 3)) (.nd (.lf 12) (.lf 6))) (.nd (.nd (.lf 11) (.lf 1)) (.nd (.lf 14) (.lf 4)))))
  | 29 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 1) (.lf 3))) (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 11) (.lf 9)))) (.nd (.nd (.nd (.lf 7) (.lf 5)) (.nd (.lf 4) (.lf 6))) (.nd (.nd (.lf 13) (.lf 15)) (.nd (.lf 14) (.lf 12)))))
  | 30 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 7) (.lf 15)) (.nd (.lf 3) (.lf 11))) (.nd (.nd (.lf 13) (.lf 5)) (.nd (.lf 9) (.lf 1)))))
  | 31 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 9) (.lf 11))) (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 3) (.lf 1)))) (.nd (.nd (.nd (.lf 7) (.lf 5)) (.nd (.lf 12) (.lf 14))) (.nd (.nd (.lf 13) (.lf 15)) (.nd (.lf 6) (.lf 4)))))
  | _ + 32 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 7) (.lf 15)) (.nd (.lf 11) (.lf 3))) (.nd (.nd (.lf 13) (.lf 5)) (.nd (.lf 1) (.lf 9)))))
private def autG_c4c4 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))))
  | 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 5) (.lf 15))) (.nd (.nd (.lf 2) (.lf 8)) (.nd (.lf 7) (.lf 13)))) (.nd (.nd (.nd (.lf 1) (.lf 11)) (.nd (.lf 6) (.lf 12))) (.nd (.nd (.lf 3) (.lf 9)) (.nd (.lf 4) (.lf 14)))))
  | 2 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 5) (.lf 15))) (.nd (.nd (.lf 8) (.lf 2)) (.nd (.lf 13) (.lf 7)))) (.nd (.nd (.nd (.lf 12) (.lf 6)) (.nd (.lf 1) (.lf 11))) (.nd (.nd (.lf 4) (.lf 14)) (.nd (.lf 9) (.lf 3)))))
  | 3 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13)))))
  | 4 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 15) (.lf 5))) (.nd (.nd (.lf 8) (.lf 2)) (.nd (.lf 7) (.lf 13)))) (.nd (.nd (.nd (.lf 6) (.lf 12)) (.nd (.lf 1) (.lf 11))) (.nd (.nd (.lf 14) (.lf 4)) (.nd (.lf 9) (.lf 3)))))
  | 5 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 5) (.lf 13)) (.nd (.lf 1) (.lf 9))) (.nd (.nd (.lf 15) (.lf 7)) (.nd (.lf 11) (.lf 3)))))
  | 6 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 7) (.lf 13))) (.nd (.nd (.lf 2) (.lf 8)) (.nd (.lf 5) (.lf 15)))) (.nd (.nd (.nd (.lf 1) (.lf 11)) (.nd (.lf 4) (.lf 14))) (.nd (.nd (.lf 3) (.lf 9)) (.nd (.lf 6) (.lf 12)))))
  | 7 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 13) (.lf 7))) (.nd (.nd (.lf 8) (.lf 2)) (.nd (.lf 5) (.lf 15)))) (.nd (.nd (.nd (.lf 4) (.lf 14)) (.nd (.lf 1) (.lf 11))) (.nd (.nd (.lf 12) (.lf 6)) (.nd (.lf 9) (.lf 3)))))
  | 8 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 7) (.lf 15)) (.nd (.lf 1) (.lf 9))) (.nd (.nd (.lf 13) (.lf 5)) (.nd (.lf 11) (.lf 3)))))
  | 9 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 13) (.lf 5)) (.nd (.lf 1) (.lf 9))) (.nd (.nd (.lf 7) (.lf 15)) (.nd (.lf 11) (.lf 3)))))
  | 10 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 7) (.lf 13))) (.nd (.nd (.lf 8) (.lf 2)) (.nd (.lf 15) (.lf 5)))) (.nd (.nd (.nd (.lf 14) (.lf 4)) (.nd (.lf 1) (.lf 11))) (.nd (.nd (.lf 6) (.lf 12)) (.nd (.lf 9) (.lf 3)))))
  | 11 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 1) (.lf 3))) (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 9) (.lf 11)))) (.nd (.nd (.nd (.lf 4) (.lf 6)) (.nd (.lf 5) (.lf 7))) (.nd (.nd (.lf 12) (.lf 14)) (.nd (.lf 13) (.lf 15)))))
  | 12 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 1) (.lf 3))) (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 9) (.lf 11)))) (.nd (.nd (.nd (.lf 14) (.lf 12)) (.nd (.lf 15) (.lf 13))) (.nd (.nd (.lf 6) (.lf 4)) (.nd (.lf 7) (.lf 5)))))
  | 13 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 1) (.lf 3))) (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 9) (.lf 11)))) (.nd (.nd (.nd (.lf 12) (.lf 14)) (.nd (.lf 13) (.lf 15))) (.nd (.nd (.lf 4) (.lf 6)) (.nd (.lf 5) (.lf 7)))))
  | 14 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 1) (.lf 3))) (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 9) (.lf 11)))) (.nd (.nd (.nd (.lf 6) (.lf 4)) (.nd (.lf 7) (.lf 5))) (.nd (.nd (.lf 14) (.lf 12)) (.nd (.lf 15) (.lf 13)))))
  | 15 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 9) (.lf 11))) (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 1) (.lf 3)))) (.nd (.nd (.nd (.lf 4) (.lf 6)) (.nd (.lf 13) (.lf 15))) (.nd (.nd (.lf 12) (.lf 14)) (.nd (.lf 5) (.lf 7)))))
  | 16 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 11) (.lf 9))) (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 1) (.lf 3)))) (.nd (.nd (.nd (.lf 15) (.lf 13)) (.nd (.lf 6) (.lf 4))) (.nd (.nd (.lf 5) (.lf 7)) (.nd (.lf 12) (.lf 14)))))
  | 17 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 1) (.lf 3))) (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 11) (.lf 9)))) (.nd (.nd (.nd (.lf 5) (.lf 7)) (.nd (.lf 6) (.lf 4))) (.nd (.nd (.lf 15) (.lf 13)) (.nd (.lf 12) (.lf 14)))))
  | 18 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 9) (.lf 11))) (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 1) (.lf 3)))) (.nd (.nd (.nd (.lf 12) (.lf 14)) (.nd (.lf 5) (.lf 7))) (.nd (.nd (.lf 4) (.lf 6)) (.nd (.lf 13) (.lf 15)))))
  | 19 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 9) (.lf 11))) (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 1) (.lf 3)))) (.nd (.nd (.nd (.lf 6) (.lf 4)) (.nd (.lf 15) (.lf 13))) (.nd (.nd (.lf 14) (.lf 12)) (.nd (.lf 7) (.lf 5)))))
  | 20 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))))
  | 21 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 11) (.lf 9))) (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 1) (.lf 3)))) (.nd (.nd (.nd (.lf 13) (.lf 15)) (.nd (.lf 4) (.lf 6))) (.nd (.nd (.lf 7) (.lf 5)) (.nd (.lf 14) (.lf 12)))))
  | 22 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 1) (.lf 3))) (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 11) (.lf 9)))) (.nd (.nd (.nd (.lf 7) (.lf 5)) (.nd (.lf 4) (.lf 6))) (.nd (.nd (.lf 13) (.lf 15)) (.nd (.lf 14) (.lf 12)))))
  | 23 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 13) (.lf 7))) (.nd (.nd (.lf 2) (.lf 8)) (.nd (.lf 15) (.lf 5)))) (.nd (.nd (.nd (.lf 11) (.lf 1)) (.nd (.lf 4) (.lf 14))) (.nd (.nd (.lf 9) (.lf 3)) (.nd (.lf 6) (.lf 12)))))
  | 24 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 11) (.lf 9))) (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 1) (.lf 3)))) (.nd (.nd (.nd (.lf 7) (.lf 5)) (.nd (.lf 14) (.lf 12))) (.nd (.nd (.lf 13) (.lf 15)) (.nd (.lf 4) (.lf 6)))))
  | 25 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5)))))
  | 26 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 1) (.lf 3))) (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 11) (.lf 9)))) (.nd (.nd (.nd (.lf 15) (.lf 13)) (.nd (.lf 12) (.lf 14))) (.nd (.nd (.lf 5) (.lf 7)) (.nd (.lf 6) (.lf 4)))))
  | 27 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 2)) (.nd (.lf 1) (.lf 3))) (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 11) (.lf 9)))) (.nd (.nd (.nd (.lf 13) (.lf 15)) (.nd (.lf 14) (.lf 12))) (.nd (.nd (.lf 7) (.lf 5)) (.nd (.lf 4) (.lf 6)))))
  | 28 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 15) (.lf 5))) (.nd (.nd (.lf 2) (.lf 8)) (.nd (.lf 13) (.lf 7)))) (.nd (.nd (.nd (.lf 11) (.lf 1)) (.nd (.lf 6) (.lf 12))) (.nd (.nd (.lf 9) (.lf 3)) (.nd (.lf 4) (.lf 14)))))
  | 29 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 5) (.lf 15))) (.nd (.nd (.lf 8) (.lf 2)) (.nd (.lf 13) (.lf 7)))) (.nd (.nd (.nd (.lf 4) (.lf 14)) (.nd (.lf 9) (.lf 3))) (.nd (.nd (.lf 12) (.lf 6)) (.nd (.lf 1) (.lf 11)))))
  | 30 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 15) (.lf 7)) (.nd (.lf 11) (.lf 3))) (.nd (.nd (.lf 5) (.lf 13)) (.nd (.lf 1) (.lf 9)))))
  | 31 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 10)) (.nd (.lf 15) (.lf 5))) (.nd (.nd (.lf 8) (.lf 2)) (.nd (.lf 7) (.lf 13)))) (.nd (.nd (.nd (.lf 14) (.lf 4)) (.nd (.lf 9) (.lf 3))) (.nd (.nd (.lf 6) (.lf 12)) (.nd (.lf 1) (.lf 11)))))
  | _ + 32 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 7) (.lf 15)) (.nd (.lf 11) (.lf 3))) (.nd (.nd (.lf 13) (.lf 5)) (.nd (.lf 1) (.lf 9)))))
private theorem auts_ok_c4c4 : ∀ a, validModelAut .c4c4 (autF_c4c4 a) (autG_c4c4 a) = true := by
  intro a; match a with
  | 0 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 1 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 2 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 3 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 4 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 5 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 6 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 7 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 8 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 9 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 10 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 11 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 12 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 13 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 14 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 15 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 16 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 17 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 18 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 19 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 20 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 21 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 22 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 23 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 24 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 25 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 26 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 27 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 28 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 29 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 30 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | 31 => dsimp only [autF_c4c4, autG_c4c4]; rfl
  | _ + 32 => dsimp only [autF_c4c4, autG_c4c4]; rfl
private def horOf_c4c4 (_ : Nat) : BTree Nat := sfHor_47
private def twOf_c4c4 (_ : Nat) : Fin 16 → BTree Nat := sfTwOf_47
private def cmask4_c4c4 (_ : Nat) : Nat := 4122
private theorem hor_ok_c4c4 : ∀ slot, horMatchesMask .c4c4 (horOf_c4c4 slot) (cmask4_c4c4 slot) = true := fun _ => by dsimp only [horOf_c4c4, cmask4_c4c4]; rfl
private theorem tw_ok_c4c4 : ∀ slot (t' : Fin 16), allLt 16 (fun x => Nat.beq ((twOf_c4c4 slot t').get x % 16) (SmallModel.c4c4.addNat x t'.val)) = true := by
  intro slot t'
  have ht : ∀ y : Fin 16, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13 ∨ y = 14 ∨ y = 15 := by decide
  dsimp only [twOf_c4c4]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem base4_c4c4 : ∀ slot (t' : Fin 16) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
    HasSimpleThreeDecomp (m' * 16) (layeredAdj m' 16 SmallModel.c4c4.order_pos (horAdjT 16 (horOf_c4c4 slot)) (twistFnT 16 (twOf_c4c4 slot t') SmallModel.c4c4.order_pos)) := by
  intro slot t' m' hm'
  exact sfFibre_47_all t' m' hm'
private def entries4_c4c4 : List FastEntry := [⟨4122, 0, 0⟩, ⟨32810, 0, 1⟩, ⟨36912, 0, 2⟩, ⟨16458, 0, 3⟩, ⟨49248, 0, 4⟩, ⟨8330, 0, 6⟩, ⟨12432, 0, 7⟩, ⟨24768, 0, 8⟩, ⟨6672, 0, 15⟩, ⟨35360, 0, 16⟩, ⟨19008, 0, 19⟩, ⟨10880, 0, 21⟩]
theorem dispatch4_c4c4 (mask : Nat) (t : Fin 16) (m : Nat)
    (h_inv : isInvClosedMask .c4c4 mask = true)
    (h_val : isValidMask .c4c4 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 16)
      (layeredAdj m 16 SmallModel.c4c4.order_pos (maskAdj .c4c4 mask) (fun x => SmallModel.c4c4.add x t)) :=
  dispatch4_fast .c4c4 reps_c4c4 horOf_c4c4 twOf_c4c4 cmask4_c4c4 autF_c4c4 autG_c4c4 entries4_c4c4 rfl rfl auts_ok_c4c4 hor_ok_c4c4 rfl rfl tw_ok_c4c4 base4_c4c4 mask t m h_inv h_val hm
private def nbrOf_c4c4 : Nat → BTree Nat
  | 0 => soNbr_75
  | 1 => soNbr_76
  | 2 => soNbr_77
  | _ + 3 => soNbr_78
private def cmask6_c4c4 : Nat → Nat
  | 0 => 36922
  | 1 => 20570
  | 2 => 4382
  | _ + 3 => 33070
private theorem nbr_ok_c4c4 : ∀ slot, sexticMatchesMask .c4c4 (nbrOf_c4c4 slot) (cmask6_c4c4 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [nbrOf_c4c4, cmask6_c4c4]; rfl
  | 1 => dsimp only [nbrOf_c4c4, cmask6_c4c4]; rfl
  | 2 => dsimp only [nbrOf_c4c4, cmask6_c4c4]; rfl
  | _ + 3 => dsimp only [nbrOf_c4c4, cmask6_c4c4]; rfl
private theorem base6_c4c4 : ∀ slot, HasSimpleThreeDecomp 16 (sexticAdjT 16 (nbrOf_c4c4 slot)) := by
  intro slot
  match slot with
  | 0 => exact soDecomp_75
  | 1 => exact soDecomp_76
  | 2 => exact soDecomp_77
  | _ + 3 => exact soDecomp_78
private def entries6_c4c4 : List FastEntry := [⟨36922, 0, 0⟩, ⟨20570, 1, 0⟩, ⟨49258, 0, 1⟩, ⟨53360, 1, 5⟩, ⟨12442, 0, 6⟩, ⟨41130, 1, 6⟩, ⟨45232, 1, 7⟩, ⟨24778, 0, 3⟩, ⟨28880, 1, 9⟩, ⟨57568, 1, 10⟩, ⟨4382, 2, 0⟩, ⟨33070, 3, 0⟩, ⟨37172, 3, 11⟩, ⟨16718, 2, 3⟩, ⟨49508, 3, 12⟩, ⟨8590, 3, 3⟩, ⟨12692, 3, 13⟩, ⟨25028, 3, 14⟩, ⟨6682, 1, 11⟩, ⟨35370, 1, 17⟩, ⟨39472, 0, 18⟩, ⟨19018, 1, 14⟩, ⟨23120, 1, 20⟩, ⟨51808, 0, 19⟩, ⟨10890, 1, 22⟩, ⟨14992, 0, 15⟩, ⟨43680, 1, 23⟩, ⟨27328, 0, 24⟩, ⟨6932, 2, 15⟩, ⟨35620, 3, 25⟩, ⟨19268, 2, 19⟩, ⟨11140, 3, 20⟩, ⟨5150, 3, 6⟩, ⟨33838, 2, 1⟩, ⟨37940, 3, 26⟩, ⟨17486, 3, 1⟩, ⟨50276, 3, 17⟩, ⟨9358, 2, 6⟩, ⟨13460, 3, 22⟩, ⟨25796, 3, 27⟩, ⟨5402, 3, 7⟩, ⟨34090, 3, 5⟩, ⟨38192, 2, 2⟩, ⟨17738, 3, 10⟩, ⟨50528, 2, 4⟩, ⟨9610, 3, 9⟩, ⟨13712, 2, 7⟩, ⟨26048, 2, 8⟩, ⟨7700, 3, 23⟩, ⟨36388, 2, 16⟩, ⟨20036, 3, 28⟩, ⟨11908, 2, 21⟩, ⟨7952, 3, 29⟩, ⟨36640, 3, 30⟩, ⟨20288, 3, 31⟩, ⟨12160, 3, 32⟩]
theorem dispatch6_c4c4 (mask : Nat)
    (h_inv : isInvClosedMask .c4c4 mask = true)
    (h_val : isValidMask .c4c4 6 mask = true) :
    HasSimpleThreeDecomp SmallModel.c4c4.order (maskAdj .c4c4 mask) :=
  dispatch6_fast .c4c4 reps_c4c4 nbrOf_c4c4 cmask6_c4c4 autF_c4c4 autG_c4c4 entries6_c4c4 rfl rfl auts_ok_c4c4 nbr_ok_c4c4 rfl rfl base6_c4c4 mask h_inv h_val

end SmallDispatch
end AlspachSixReg
