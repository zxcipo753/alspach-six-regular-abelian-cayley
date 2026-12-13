import AlspachSixReg.SmallFibreDispatchCore
import AlspachSixReg.SmallFibreDispatch0
import AlspachSixReg.SmallFibreDispatch1
import AlspachSixReg.SmallFibreDispatch2
import AlspachSixReg.SmallFibreDispatch3

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AlspachSixReg
namespace SmallDispatch

theorem dispatch_small_fibre (M : SmallModel) (mask : Nat) (t : Fin M.order) (m : Nat)
    (h_inv : isInvClosedMask M mask = true)
    (h_val : isValidMask M 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * M.order)
      (layeredAdj m M.order M.order_pos (maskAdj M mask) (fun x => M.add x t)) := by
  cases M
  · exact dispatch4_z5 mask t m h_inv h_val hm
  · exact dispatch4_z6 mask t m h_inv h_val hm
  · exact dispatch4_z7 mask t m h_inv h_val hm
  · exact dispatch4_c2c4 mask t m h_inv h_val hm
  · exact dispatch4_z8 mask t m h_inv h_val hm
  · exact dispatch4_c3c3 mask t m h_inv h_val hm
  · exact dispatch4_z9 mask t m h_inv h_val hm
  · exact dispatch4_z10 mask t m h_inv h_val hm
  · exact dispatch4_z11 mask t m h_inv h_val hm
  · exact dispatch4_c2c6 mask t m h_inv h_val hm
  · exact dispatch4_z12 mask t m h_inv h_val hm
  · exact dispatch4_z13 mask t m h_inv h_val hm
  · exact dispatch4_z14 mask t m h_inv h_val hm
  · exact dispatch4_z15 mask t m h_inv h_val hm
  · exact dispatch4_c2c2c4 mask t m h_inv h_val hm
  · exact dispatch4_c2c8 mask t m h_inv h_val hm
  · exact dispatch4_c4c4 mask t m h_inv h_val hm
  · exact dispatch4_z16 mask t m h_inv h_val hm

theorem dispatch_small_order (M : SmallModel) (mask : Nat)
    (h_inv : isInvClosedMask M mask = true)
    (h_val : isValidMask M 6 mask = true) :
    HasSimpleThreeDecomp M.order (maskAdj M mask) := by
  cases M
  · exact dispatch6_z5 mask h_inv h_val
  · exact dispatch6_z6 mask h_inv h_val
  · exact dispatch6_z7 mask h_inv h_val
  · exact dispatch6_c2c4 mask h_inv h_val
  · exact dispatch6_z8 mask h_inv h_val
  · exact dispatch6_c3c3 mask h_inv h_val
  · exact dispatch6_z9 mask h_inv h_val
  · exact dispatch6_z10 mask h_inv h_val
  · exact dispatch6_z11 mask h_inv h_val
  · exact dispatch6_c2c6 mask h_inv h_val
  · exact dispatch6_z12 mask h_inv h_val
  · exact dispatch6_z13 mask h_inv h_val
  · exact dispatch6_z14 mask h_inv h_val
  · exact dispatch6_z15 mask h_inv h_val
  · exact dispatch6_c2c2c4 mask h_inv h_val
  · exact dispatch6_c2c8 mask h_inv h_val
  · exact dispatch6_c4c4 mask h_inv h_val
  · exact dispatch6_z16 mask h_inv h_val

end SmallDispatch
end AlspachSixReg
