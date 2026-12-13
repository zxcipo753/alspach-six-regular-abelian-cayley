import AlspachSixReg.SpecGate
import AlspachSixReg.Reflection
import AlspachSixReg.MirrorExtension
import AlspachSixReg.FastMirrorCheck
import AlspachSixReg.FourInvOrbits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace AlspachSixReg

theorem extend_tree_zero {w : Nat} (hw : 0 < w)
    (hor tw : BTree Nat)
    (h4 : TransverseLayerDecomp 4 w (by decide) hw (horAdjT w hor) (twistFnT w tw hw))
    (h3 : TransverseLayerDecomp 3 w (by decide) hw (horAdjT w hor) (twistFnT w tw hw))
    (m : Nat) (hm : 3 ≤ m) :
    HasSimpleThreeDecomp (m * w) (layeredAdj m w hw (horAdjT w hor) (twistFnT w tw hw)) := by
  by_cases hpar : m % 2 = 0
  · have hEq : 4 + 2 * ((m - 4) / 2) = m := by omega
    have hD := mirror_extend_all h4 ((m - 4) / 2)
    rw [← hEq]; exact hD
  · have hEq : 3 + 2 * ((m - 3) / 2) = m := by omega
    have hD := mirror_extend_all h3 ((m - 3) / 2)
    rw [← hEq]; exact hD

theorem extend_tree_nz {w : Nat} (hw : 0 < w)
    (hor tw : BTree Nat)
    (h2 : TransverseLayerDecomp 2 w (by decide) hw (horAdjT w hor) (twistFnT w tw hw))
    (h3 : TransverseLayerDecomp 3 w (by decide) hw (horAdjT w hor) (twistFnT w tw hw))
    (m : Nat) (hm : 2 ≤ m) :
    HasSimpleThreeDecomp (m * w) (layeredAdj m w hw (horAdjT w hor) (twistFnT w tw hw)) := by
  by_cases hpar : m % 2 = 0
  · have hEq : 2 + 2 * ((m - 2) / 2) = m := by omega
    have hD := mirror_extend_all h2 ((m - 2) / 2)
    rw [← hEq]; exact hD
  · have hEq : 3 + 2 * ((m - 3) / 2) = m := by omega
    have hD := mirror_extend_all h3 ((m - 3) / 2)
    rw [← hEq]; exact hD

def permOfTree (w : Nat) (hw : 0 < w) (tr : BTree Nat) (x : Fin w) : Fin w :=
  ⟨tr.get x.val % w, Nat.mod_lt _ hw⟩

theorem permOfTree_bij {w : Nat} {hw : 0 < w} (f g : BTree Nat)
    (hfg : allLt w (fun x => Nat.beq (g.get (f.get x % w) % w) x) = true)
    (hgf : allLt w (fun x => Nat.beq (f.get (g.get x % w) % w) x) = true) :
    IsBijective (permOfTree w hw f) := by
  have h1 := (allLt_iff w _).mp hfg
  have h2 := (allLt_iff w _).mp hgf
  constructor
  · intro x y hxy
    have hv : f.get x.val % w = f.get y.val % w := congrArg Fin.val hxy
    have hx := Nat.eq_of_beq_eq_true (h1 x.val x.isLt)
    have hy := Nat.eq_of_beq_eq_true (h1 y.val y.isLt)
    apply Fin.ext; rw [← hx, hv, hy]
  · intro y
    refine ⟨permOfTree w hw g y, Fin.ext ?_⟩
    exact Nat.eq_of_beq_eq_true (h2 y.val y.isLt)

def horBoolT (hor : BTree Nat) (x y : Nat) : Bool :=
  Nat.beq (hor.get (4 * x)) y || Nat.beq (hor.get (4 * x + 1)) y ||
  Nat.beq (hor.get (4 * x + 2)) y || Nat.beq (hor.get (4 * x + 3)) y

private theorem horBoolT_iff {w : Nat} (hor : BTree Nat) (x y : Fin w) :
    horBoolT hor x.val y.val = true ↔ horAdjT w hor x y := by
  simp only [horBoolT, horAdjT, Bool.or_eq_true, Nat.beq_eq, or_assoc]

def horPairCheck (w : Nat) (hor f : BTree Nat) (x y : Nat) : Bool :=
  Bool.beq (horBoolT hor x y) (horBoolT hor (f.get x % w) (f.get y % w))

theorem transport_tree_orbit {m w : Nat} (hw : 0 < w)
    (hor tw1 tw2 f g : BTree Nat)
    (hfg : allLt w (fun x => Nat.beq (g.get (f.get x % w) % w) x) = true)
    (hgf : allLt w (fun x => Nat.beq (f.get (g.get x % w) % w) x) = true)
    (hB : allLt w (fun x => allLt w (fun y => horPairCheck w hor f x y)) = true)
    (hT : allLt w (fun x => Nat.beq (f.get (tw1.get x % w) % w) (tw2.get (f.get x % w) % w)) = true)
    (h : HasSimpleThreeDecomp (m * w) (layeredAdj m w hw (horAdjT w hor) (twistFnT w tw1 hw))) :
    HasSimpleThreeDecomp (m * w) (layeredAdj m w hw (horAdjT w hor) (twistFnT w tw2 hw)) := by
  refine layeredAdj_transport_fibre (permOfTree w hw f) (permOfTree_bij f g hfg hgf) ?_ ?_ h
  · intro x y
    have hb := (allLt_iff w _).mp ((allLt_iff w _).mp hB x.val x.isLt) y.val y.isLt
    have heq : horBoolT hor x.val y.val = horBoolT hor (f.get x.val % w) (f.get y.val % w) :=
      eq_of_beq hb
    rw [← horBoolT_iff hor x y, ← horBoolT_iff hor (permOfTree w hw f x) (permOfTree w hw f y)]
    change horBoolT hor x.val y.val = true ↔ horBoolT hor (f.get x.val % w) (f.get y.val % w) = true
    rw [heq]
  · intro x
    have ht := (allLt_iff w _).mp hT x.val x.isLt
    apply Fin.ext
    exact Nat.eq_of_beq_eq_true ht

end AlspachSixReg
