import AlspachSixReg.SmallFibreDispatchCore
import AlspachSixReg.SmallFibreSeeds1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace AlspachSixReg
namespace SmallDispatch

-- ==================== Model c2c2c4 (w=16, 92 auts, 1 fibres, 48 4-sets, 10 certs, 252 6-sets) ====================
private def reps_c2c2c4 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
private def autF_c2c2c4 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))))
  | 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))))
  | 2 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))))
  | 3 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 6) (.lf 14)))))
  | 4 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 7) (.lf 15)))))
  | 5 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 5) (.lf 13)))))
  | 6 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13)))))
  | 7 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 5) (.lf 13)))))
  | 8 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 7) (.lf 15)))))
  | 9 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))))
  | 10 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15)))))
  | 11 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15)))))
  | 12 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12)))))
  | 13 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))))
  | 14 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))))
  | 15 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13)))))
  | 16 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13)))))
  | 17 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13)))))
  | 18 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12)))))
  | 19 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 6) (.lf 14)))))
  | 20 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12)))))
  | 21 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))))
  | 22 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))))
  | 23 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 14) (.lf 6)))))
  | 24 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 7) (.lf 15)))))
  | 25 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5)))))
  | 26 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 12) (.lf 4)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 5) (.lf 13)))))
  | 27 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))))
  | 28 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15)))))
  | 29 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 12) (.lf 4)))))
  | 30 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))))
  | 31 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13)))))
  | 32 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5)))))
  | 33 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 15) (.lf 7)))))
  | 34 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))))
  | 35 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))))
  | 36 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))))
  | 37 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 14) (.lf 6)))))
  | 38 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 5) (.lf 13)))))
  | 39 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 12) (.lf 4)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5)))))
  | 40 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 12) (.lf 4)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 7) (.lf 15)))))
  | 41 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))))
  | 42 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 12) (.lf 4)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15)))))
  | 43 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 12) (.lf 4)))))
  | 44 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))))
  | 45 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12)))))
  | 46 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13)))))
  | 47 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5)))))
  | 48 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 12) (.lf 4)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 15) (.lf 7)))))
  | 49 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))))
  | 50 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 12) (.lf 4)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 14) (.lf 6)))))
  | 51 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))))
  | 52 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))))
  | 53 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 6) (.lf 14)))))
  | 54 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13)))))
  | 55 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 12) (.lf 4)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13)))))
  | 56 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 12) (.lf 4)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 6) (.lf 14)))))
  | 57 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12)))))
  | 58 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12)))))
  | 59 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 14) (.lf 6)))))
  | 60 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 12) (.lf 4)))))
  | 61 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))))
  | 62 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))))
  | 63 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 15) (.lf 7)))))
  | 64 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 13) (.lf 5)))))
  | 65 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 12) (.lf 4)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 13) (.lf 5)))))
  | 66 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 15) (.lf 7)))))
  | 67 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 6) (.lf 14)))))
  | 68 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7)))))
  | 69 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7)))))
  | 70 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 12) (.lf 4)))))
  | 71 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 12) (.lf 4)))))
  | 72 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5)))))
  | 73 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5)))))
  | 74 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 6) (.lf 14)))))
  | 75 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5)))))
  | 76 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 12) (.lf 4)))))
  | 77 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 12) (.lf 4)))))
  | 78 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5)))))
  | 79 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 12) (.lf 4))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7)))))
  | 80 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 13) (.lf 5)))))
  | 81 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 14) (.lf 6)))))
  | 82 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 12) (.lf 4)))))
  | 83 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 12) (.lf 4)))))
  | 84 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 13) (.lf 5)))))
  | 85 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 12) (.lf 4)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 14) (.lf 6)))))
  | 86 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 12) (.lf 4)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7)))))
  | 87 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 12) (.lf 4)))))
  | 88 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 12) (.lf 4)))))
  | 89 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 14) (.lf 6)))))
  | 90 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 12) (.lf 4)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 6) (.lf 14)))))
  | _ + 91 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12)))))
private def autG_c2c2c4 : Nat → BTree Nat
  | 0 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))))
  | 1 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))))
  | 2 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13)))))
  | 3 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 6) (.lf 14)))))
  | 4 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 7) (.lf 15)))))
  | 5 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12)))))
  | 6 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13)))))
  | 7 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))))
  | 8 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15)))))
  | 9 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))))
  | 10 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 7) (.lf 15)))))
  | 11 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15)))))
  | 12 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12)))))
  | 13 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 5) (.lf 13)))))
  | 14 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 6) (.lf 14)))))
  | 15 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))))
  | 16 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13)))))
  | 17 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 6) (.lf 14)))))
  | 18 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 6) (.lf 14)))))
  | 19 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13)))))
  | 20 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 5) (.lf 13)))))
  | 21 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))))
  | 22 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))))
  | 23 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 6) (.lf 14)))))
  | 24 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 7) (.lf 15)))))
  | 25 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5)))))
  | 26 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 4) (.lf 12)))))
  | 27 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))))
  | 28 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 7) (.lf 15)))))
  | 29 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 4) (.lf 12)))))
  | 30 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 13) (.lf 5)))))
  | 31 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))))
  | 32 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 6) (.lf 14)))))
  | 33 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 15) (.lf 7)))))
  | 34 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))))
  | 35 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))))
  | 36 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5)))))
  | 37 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 14) (.lf 6)))))
  | 38 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 4) (.lf 12)))))
  | 39 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 5) (.lf 13)))))
  | 40 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 7) (.lf 15)))))
  | 41 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))))
  | 42 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 7) (.lf 15)))))
  | 43 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 4) (.lf 12)))))
  | 44 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 14) (.lf 6)))))
  | 45 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12)))))
  | 46 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5)))))
  | 47 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 14) (.lf 6)))))
  | 48 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 15) (.lf 7)))))
  | 49 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13)))))
  | 50 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 5) (.lf 13)))))
  | 51 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))))
  | 52 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 7) (.lf 15)))))
  | 53 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 14) (.lf 6)))))
  | 54 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 14) (.lf 6)))))
  | 55 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 13) (.lf 5)))))
  | 56 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 13) (.lf 5)))))
  | 57 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12)))))
  | 58 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12)))))
  | 59 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5)))))
  | 60 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 4) (.lf 12)))))
  | 61 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))))
  | 62 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5)))))
  | 63 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 15) (.lf 7)))))
  | 64 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 4) (.lf 12)))))
  | 65 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 4) (.lf 12)))))
  | 66 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7)))))
  | 67 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))))
  | 68 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 15) (.lf 7)))))
  | 69 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7)))))
  | 70 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 5) (.lf 13)))))
  | 71 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 6) (.lf 14)))))
  | 72 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))))
  | 73 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5)))))
  | 74 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12)))))
  | 75 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 5) (.lf 13)))))
  | 76 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 5) (.lf 13)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 14) (.lf 6)))))
  | 77 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 5) (.lf 13)))))
  | 78 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 6) (.lf 14)))))
  | 79 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 15) (.lf 7)))))
  | 80 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))))
  | 81 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 4) (.lf 12)))))
  | 82 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 6) (.lf 14))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 13) (.lf 5)))))
  | 83 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 6) (.lf 14)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 13) (.lf 5)))))
  | 84 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12)))))
  | 85 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 4) (.lf 12)))))
  | 86 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 15) (.lf 7)))))
  | 87 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 4) (.lf 12)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 14) (.lf 6)))))
  | 88 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 15) (.lf 7))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 4) (.lf 12)))))
  | 89 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 5) (.lf 13))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 15) (.lf 7)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 4) (.lf 12)))))
  | 90 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 14) (.lf 6))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 7) (.lf 15)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 13) (.lf 5))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 4) (.lf 12)))))
  | _ + 91 => (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 7) (.lf 15))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 14) (.lf 6)))) (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 4) (.lf 12))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 13) (.lf 5)))))
private theorem auts_ok_c2c2c4 : ∀ a, validModelAut .c2c2c4 (autF_c2c2c4 a) (autG_c2c2c4 a) = true := by
  intro a; match a with
  | 0 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 1 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 2 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 3 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 4 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 5 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 6 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 7 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 8 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 9 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 10 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 11 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 12 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 13 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 14 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 15 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 16 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 17 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 18 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 19 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 20 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 21 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 22 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 23 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 24 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 25 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 26 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 27 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 28 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 29 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 30 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 31 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 32 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 33 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 34 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 35 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 36 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 37 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 38 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 39 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 40 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 41 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 42 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 43 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 44 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 45 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 46 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 47 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 48 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 49 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 50 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 51 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 52 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 53 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 54 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 55 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 56 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 57 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 58 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 59 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 60 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 61 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 62 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 63 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 64 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 65 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 66 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 67 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 68 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 69 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 70 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 71 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 72 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 73 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 74 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 75 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 76 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 77 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 78 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 79 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 80 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 81 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 82 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 83 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 84 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 85 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 86 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 87 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 88 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 89 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | 90 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
  | _ + 91 => dsimp only [autF_c2c2c4, autG_c2c2c4]; rfl
private def horOf_c2c2c4 (_ : Nat) : BTree Nat := sfHor_42
private def twOf_c2c2c4 (_ : Nat) : Fin 16 → BTree Nat := sfTwOf_42
private def cmask4_c2c2c4 (_ : Nat) : Nat := 4118
private theorem hor_ok_c2c2c4 : ∀ slot, horMatchesMask .c2c2c4 (horOf_c2c2c4 slot) (cmask4_c2c2c4 slot) = true := fun _ => by dsimp only [horOf_c2c2c4, cmask4_c2c2c4]; rfl
private theorem tw_ok_c2c2c4 : ∀ slot (t' : Fin 16), allLt 16 (fun x => Nat.beq ((twOf_c2c2c4 slot t').get x % 16) (SmallModel.c2c2c4.addNat x t'.val)) = true := by
  intro slot t'
  have ht : ∀ y : Fin 16, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13 ∨ y = 14 ∨ y = 15 := by decide
  dsimp only [twOf_c2c2c4]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem base4_c2c2c4 : ∀ slot (t' : Fin 16) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
    HasSimpleThreeDecomp (m' * 16) (layeredAdj m' 16 SmallModel.c2c2c4.order_pos (horAdjT 16 (horOf_c2c2c4 slot)) (twistFnT 16 (twOf_c2c2c4 slot t') SmallModel.c2c2c4.order_pos)) := by
  intro slot t' m' hm'
  exact sfFibre_42_all t' m' hm'
private def entries4_c2c2c4 : List FastEntry := [⟨4118, 0, 0⟩, ⟨4122, 0, 1⟩, ⟨4124, 0, 2⟩, ⟨8230, 0, 3⟩, ⟨8234, 0, 4⟩, ⟨8236, 0, 5⟩, ⟨16454, 0, 6⟩, ⟨16458, 0, 7⟩, ⟨16460, 0, 8⟩, ⟨32902, 0, 12⟩, ⟨32906, 0, 13⟩, ⟨32908, 0, 14⟩, ⟨4628, 0, 21⟩, ⟨4632, 0, 22⟩, ⟨8740, 0, 23⟩, ⟨8744, 0, 24⟩, ⟨16964, 0, 25⟩, ⟨16968, 0, 26⟩, ⟨33412, 0, 29⟩, ⟨33416, 0, 30⟩, ⟨5138, 0, 35⟩, ⟨5144, 0, 36⟩, ⟨9250, 0, 37⟩, ⟨9256, 0, 38⟩, ⟨17474, 0, 39⟩, ⟨17480, 0, 40⟩, ⟨33922, 0, 43⟩, ⟨33928, 0, 44⟩, ⟨5648, 0, 51⟩, ⟨9760, 0, 53⟩, ⟨17984, 0, 55⟩, ⟨34432, 0, 57⟩, ⟨6162, 0, 61⟩, ⟨6164, 0, 62⟩, ⟨10274, 0, 63⟩, ⟨10276, 0, 64⟩, ⟨18498, 0, 65⟩, ⟨18500, 0, 66⟩, ⟨34946, 0, 70⟩, ⟨34948, 0, 71⟩, ⟨6672, 0, 34⟩, ⟨10784, 0, 33⟩, ⟨19008, 0, 80⟩, ⟨35456, 0, 82⟩, ⟨7184, 0, 49⟩, ⟨11296, 0, 84⟩, ⟨19520, 0, 48⟩, ⟨35968, 0, 87⟩]
theorem dispatch4_c2c2c4 (mask : Nat) (t : Fin 16) (m : Nat)
    (h_inv : isInvClosedMask .c2c2c4 mask = true)
    (h_val : isValidMask .c2c2c4 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 16)
      (layeredAdj m 16 SmallModel.c2c2c4.order_pos (maskAdj .c2c2c4 mask) (fun x => SmallModel.c2c2c4.add x t)) :=
  dispatch4_fast .c2c2c4 reps_c2c2c4 horOf_c2c2c4 twOf_c2c2c4 cmask4_c2c2c4 autF_c2c2c4 autG_c2c2c4 entries4_c2c2c4 rfl rfl auts_ok_c2c2c4 hor_ok_c2c2c4 rfl rfl tw_ok_c2c2c4 base4_c2c2c4 mask t m h_inv h_val hm
private def nbrOf_c2c2c4 : Nat → BTree Nat
  | 0 => soNbr_51
  | 1 => soNbr_52
  | 2 => soNbr_53
  | 3 => soNbr_54
  | 4 => soNbr_55
  | 5 => soNbr_56
  | 6 => soNbr_57
  | 7 => soNbr_58
  | 8 => soNbr_59
  | _ + 9 => soNbr_60
private def cmask6_c2c2c4 : Nat → Nat
  | 0 => 28784
  | 1 => 12342
  | 2 => 37014
  | 3 => 20818
  | 4 => 21074
  | 5 => 4382
  | 6 => 4638
  | 7 => 4886
  | 8 => 6422
  | _ + 9 => 5654
private theorem nbr_ok_c2c2c4 : ∀ slot, sexticMatchesMask .c2c2c4 (nbrOf_c2c2c4 slot) (cmask6_c2c2c4 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [nbrOf_c2c2c4, cmask6_c2c2c4]; rfl
  | 1 => dsimp only [nbrOf_c2c2c4, cmask6_c2c2c4]; rfl
  | 2 => dsimp only [nbrOf_c2c2c4, cmask6_c2c2c4]; rfl
  | 3 => dsimp only [nbrOf_c2c2c4, cmask6_c2c2c4]; rfl
  | 4 => dsimp only [nbrOf_c2c2c4, cmask6_c2c2c4]; rfl
  | 5 => dsimp only [nbrOf_c2c2c4, cmask6_c2c2c4]; rfl
  | 6 => dsimp only [nbrOf_c2c2c4, cmask6_c2c2c4]; rfl
  | 7 => dsimp only [nbrOf_c2c2c4, cmask6_c2c2c4]; rfl
  | 8 => dsimp only [nbrOf_c2c2c4, cmask6_c2c2c4]; rfl
  | _ + 9 => dsimp only [nbrOf_c2c2c4, cmask6_c2c2c4]; rfl
private theorem base6_c2c2c4 : ∀ slot, HasSimpleThreeDecomp 16 (sexticAdjT 16 (nbrOf_c2c2c4 slot)) := by
  intro slot
  match slot with
  | 0 => exact soDecomp_51
  | 1 => exact soDecomp_52
  | 2 => exact soDecomp_53
  | 3 => exact soDecomp_54
  | 4 => exact soDecomp_55
  | 5 => exact soDecomp_56
  | 6 => exact soDecomp_57
  | 7 => exact soDecomp_58
  | 8 => exact soDecomp_59
  | _ + 9 => exact soDecomp_60
private def entries6_c2c2c4 : List FastEntry := [⟨12342, 1, 0⟩, ⟨12346, 1, 1⟩, ⟨12348, 2, 2⟩, ⟨20566, 1, 9⟩, ⟨20570, 2, 1⟩, ⟨20572, 1, 2⟩, ⟨24678, 2, 3⟩, ⟨24682, 1, 10⟩, ⟨24684, 1, 11⟩, ⟨28784, 0, 0⟩, ⟨37014, 2, 0⟩, ⟨37018, 1, 15⟩, ⟨37020, 1, 16⟩, ⟨41126, 1, 17⟩, ⟨41130, 2, 4⟩, ⟨41132, 1, 14⟩, ⟨45232, 0, 3⟩, ⟨49350, 1, 6⟩, ⟨49354, 1, 13⟩, ⟨49356, 2, 8⟩, ⟨53456, 0, 6⟩, ⟨57568, 0, 12⟩, ⟨4382, 5, 0⟩, ⟨8494, 5, 3⟩, ⟨12596, 3, 9⟩, ⟨12600, 3, 15⟩, ⟨16718, 5, 6⟩, ⟨20818, 3, 0⟩, ⟨20824, 3, 16⟩, ⟨24930, 3, 4⟩, ⟨24932, 3, 8⟩, ⟨33166, 5, 12⟩, ⟨37266, 3, 1⟩, ⟨37268, 3, 2⟩, ⟨41378, 3, 3⟩, ⟨41384, 3, 18⟩, ⟨49604, 3, 19⟩, ⟨49608, 3, 20⟩, ⟨4638, 6, 0⟩, ⟨8750, 6, 3⟩, ⟨12852, 1, 21⟩, ⟨12856, 1, 22⟩, ⟨16974, 6, 6⟩, ⟨21074, 4, 0⟩, ⟨21076, 1, 27⟩, ⟨21080, 2, 22⟩, ⟨25186, 4, 4⟩, ⟨25188, 2, 23⟩, ⟨25192, 1, 28⟩, ⟨33422, 6, 12⟩, ⟨37522, 4, 1⟩, ⟨37524, 2, 21⟩, ⟨37528, 1, 31⟩, ⟨41634, 4, 3⟩, ⟨41636, 1, 32⟩, ⟨41640, 2, 24⟩, ⟨49860, 1, 25⟩, ⟨49864, 1, 30⟩, ⟨4886, 7, 0⟩, ⟨4890, 7, 1⟩, ⟨4892, 8, 2⟩, ⟨8998, 7, 3⟩, ⟨9002, 7, 4⟩, ⟨9004, 8, 5⟩, ⟨17222, 7, 6⟩, ⟨17226, 7, 7⟩, ⟨17228, 8, 8⟩, ⟨21328, 3, 21⟩, ⟨25440, 3, 33⟩, ⟨33670, 7, 12⟩, ⟨33674, 7, 13⟩, ⟨33676, 8, 14⟩, ⟨37776, 3, 34⟩, ⟨41888, 3, 23⟩, ⟨5150, 6, 9⟩, ⟨9262, 6, 17⟩, ⟨13362, 1, 35⟩, ⟨13364, 4, 9⟩, ⟨13368, 2, 36⟩, ⟨17486, 6, 19⟩, ⟨21586, 1, 41⟩, ⟨21592, 1, 36⟩, ⟨25698, 2, 37⟩, ⟨25700, 4, 8⟩, ⟨25704, 1, 42⟩, ⟨33934, 6, 45⟩, ⟨38034, 2, 35⟩, ⟨38036, 4, 2⟩, ⟨38040, 1, 46⟩, ⟨42146, 1, 47⟩, ⟨42152, 1, 44⟩, ⟨50370, 1, 39⟩, ⟨50372, 4, 19⟩, ⟨50376, 2, 40⟩, ⟨5398, 7, 9⟩, ⟨5402, 8, 1⟩, ⟨5404, 7, 2⟩, ⟨9510, 7, 17⟩, ⟨9514, 8, 4⟩, ⟨9516, 7, 5⟩, ⟨13616, 3, 41⟩, ⟨17734, 7, 19⟩, ⟨17738, 8, 7⟩, ⟨17740, 7, 8⟩, ⟨25952, 3, 48⟩, ⟨34182, 7, 45⟩, ⟨34186, 8, 13⟩, ⟨34188, 7, 14⟩, ⟨38288, 3, 49⟩, ⟨50624, 3, 50⟩, ⟨5654, 9, 0⟩, ⟨5658, 6, 51⟩, ⟨5660, 6, 52⟩, ⟨9766, 9, 3⟩, ⟨9770, 6, 53⟩, ⟨9772, 6, 54⟩, ⟨13872, 1, 51⟩, ⟨17990, 9, 6⟩, ⟨17994, 6, 55⟩, ⟨17996, 6, 56⟩, ⟨22096, 1, 52⟩, ⟨26208, 2, 53⟩, ⟨34438, 9, 12⟩, ⟨34442, 6, 57⟩, ⟨34444, 6, 58⟩, ⟨38544, 2, 51⟩, ⟨42656, 1, 54⟩, ⟨50880, 1, 55⟩, ⟨5906, 7, 35⟩, ⟨5908, 7, 27⟩, ⟨5912, 5, 51⟩, ⟨10018, 7, 37⟩, ⟨10020, 7, 32⟩, ⟨10024, 5, 53⟩, ⟨18242, 7, 39⟩, ⟨18244, 7, 59⟩, ⟨18248, 5, 55⟩, ⟨34690, 7, 43⟩, ⟨34692, 7, 60⟩, ⟨34696, 5, 57⟩, ⟨6174, 6, 15⟩, ⟨10286, 6, 10⟩, ⟨14386, 1, 61⟩, ⟨14388, 2, 62⟩, ⟨14392, 4, 15⟩, ⟨18510, 6, 67⟩, ⟨22610, 2, 61⟩, ⟨22612, 1, 62⟩, ⟨22616, 4, 16⟩, ⟨26722, 1, 68⟩, ⟨26724, 1, 69⟩, ⟨34958, 6, 20⟩, ⟨39058, 1, 72⟩, ⟨39060, 1, 73⟩, ⟨43170, 2, 63⟩, ⟨43172, 1, 71⟩, ⟨43176, 4, 18⟩, ⟨51394, 1, 70⟩, ⟨51396, 2, 66⟩, ⟨51400, 4, 20⟩, ⟨6422, 8, 0⟩, ⟨6426, 7, 15⟩, ⟨6428, 7, 16⟩, ⟨10534, 8, 3⟩, ⟨10538, 7, 10⟩, ⟨10540, 7, 74⟩, ⟨14640, 3, 72⟩, ⟨18758, 8, 6⟩, ⟨18762, 7, 67⟩, ⟨18764, 7, 11⟩, ⟨22864, 3, 75⟩, ⟨35206, 8, 12⟩, ⟨35210, 7, 20⟩, ⟨35212, 7, 18⟩, ⟨43424, 3, 76⟩, ⟨51648, 3, 77⟩, ⟨6678, 6, 21⟩, ⟨6682, 9, 1⟩, ⟨6684, 6, 78⟩, ⟨10790, 6, 23⟩, ⟨10794, 9, 4⟩, ⟨10796, 6, 79⟩, ⟨14896, 1, 34⟩, ⟨19014, 6, 25⟩, ⟨19018, 9, 7⟩, ⟨19020, 6, 81⟩, ⟨23120, 2, 34⟩, ⟨27232, 1, 79⟩, ⟨35462, 6, 29⟩, ⟨35466, 9, 13⟩, ⟨35468, 6, 83⟩, ⟨39568, 1, 78⟩, ⟨43680, 2, 33⟩, ⟨51904, 1, 82⟩, ⟨6930, 7, 61⟩, ⟨6932, 5, 21⟩, ⟨6936, 7, 78⟩, ⟨11042, 7, 63⟩, ⟨11044, 5, 23⟩, ⟨11048, 7, 79⟩, ⟨19266, 7, 65⟩, ⟨19268, 5, 25⟩, ⟨19272, 7, 81⟩, ⟨35714, 7, 70⟩, ⟨35716, 5, 29⟩, ⟨35720, 7, 83⟩, ⟨7190, 6, 41⟩, ⟨7194, 6, 72⟩, ⟨7196, 9, 2⟩, ⟨11302, 6, 47⟩, ⟨11306, 6, 68⟩, ⟨11308, 9, 5⟩, ⟨15408, 2, 49⟩, ⟨19526, 6, 50⟩, ⟨19530, 6, 85⟩, ⟨19532, 9, 8⟩, ⟨23632, 1, 49⟩, ⟨27744, 1, 86⟩, ⟨35974, 6, 88⟩, ⟨35978, 6, 77⟩, ⟨35980, 9, 14⟩, ⟨40080, 1, 75⟩, ⟨44192, 1, 87⟩, ⟨52416, 2, 48⟩, ⟨7442, 5, 35⟩, ⟨7444, 7, 49⟩, ⟨7448, 7, 75⟩, ⟨11554, 5, 37⟩, ⟨11556, 7, 84⟩, ⟨11560, 7, 89⟩, ⟨19778, 5, 39⟩, ⟨19780, 7, 48⟩, ⟨19784, 7, 86⟩, ⟨36226, 5, 43⟩, ⟨36228, 7, 87⟩, ⟨36232, 7, 76⟩, ⟨7698, 6, 35⟩, ⟨7700, 6, 27⟩, ⟨7704, 6, 31⟩, ⟨11810, 6, 37⟩, ⟨11812, 6, 32⟩, ⟨11816, 6, 28⟩, ⟨20034, 6, 39⟩, ⟨20036, 6, 59⟩, ⟨20040, 6, 90⟩, ⟨36482, 6, 43⟩, ⟨36484, 6, 60⟩, ⟨36488, 6, 91⟩, ⟨7952, 8, 49⟩, ⟨12064, 8, 84⟩, ⟨20288, 8, 48⟩, ⟨36736, 8, 87⟩]
theorem dispatch6_c2c2c4 (mask : Nat)
    (h_inv : isInvClosedMask .c2c2c4 mask = true)
    (h_val : isValidMask .c2c2c4 6 mask = true) :
    HasSimpleThreeDecomp SmallModel.c2c2c4.order (maskAdj .c2c2c4 mask) :=
  dispatch6_fast .c2c2c4 reps_c2c2c4 nbrOf_c2c2c4 cmask6_c2c2c4 autF_c2c2c4 autG_c2c2c4 entries6_c2c2c4 rfl rfl auts_ok_c2c2c4 nbr_ok_c2c2c4 rfl rfl base6_c2c2c4 mask h_inv h_val

end SmallDispatch
end AlspachSixReg
