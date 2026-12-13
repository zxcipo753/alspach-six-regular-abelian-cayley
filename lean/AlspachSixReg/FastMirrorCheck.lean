import AlspachSixReg.SpecGate
import AlspachSixReg.Reflection
import AlspachSixReg.MirrorExtension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace AlspachSixReg

/-- Binary radix tree indexed by low-order bits for O(log n) kernel lookup. -/
inductive BTree (α : Type) where
  | lf (v : α)
  | nd (l r : BTree α)

/-- O(log n) kernel lookup using primitive `Nat.beq` (zero `Decidable` overhead). -/
def BTree.get {α : Type} : BTree α → Nat → α
  | .lf v, _ => v
  | .nd l r, i => match Nat.beq (i % 2) 0 with | true => l.get (i / 2) | false => r.get (i / 2)

/-- Horizontal adjacency on `Fin w` defined by a `BTree Nat` table `hor` (4 neighbors per `x`). -/
def horAdjT (w : Nat) (hor : BTree Nat) (x y : Fin w) : Prop :=
  hor.get (4 * x.val) = y.val ∨
  hor.get (4 * x.val + 1) = y.val ∨
  hor.get (4 * x.val + 2) = y.val ∨
  hor.get (4 * x.val + 3) = y.val

/-- Twist function `Fin w → Fin w` from a `BTree Nat` table `twist`. -/
def twistFnT (w : Nat) (twist : BTree Nat) (hw : 0 < w) (x : Fin w) : Fin w :=
  ⟨twist.get x.val % w, Nat.mod_lt _ hw⟩

/-- Compact O(log n)-lookup certificate for transverse-layer verification. -/
structure TreeLayerCert where
  v0 : BTree Nat
  v0Inv : BTree Nat
  s0 : BTree Nat
  v1 : BTree Nat
  v1Inv : BTree Nat
  s1 : BTree Nat
  v2 : BTree Nat
  v2Inv : BTree Nat
  s2 : BTree Nat
  d0 : BTree Bool
  d1 : BTree Bool
  d2 : BTree Bool

namespace FastMirror

private def neq (a b : Nat) : Bool := !(Nat.beq a b)

private theorem neq_true {a b : Nat} (h : neq a b = true) : a ≠ b := by
  intro heq; subst heq; simp [neq] at h

private theorem blt_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.blt_eq.mp h

private theorem ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private def checkTwistT (m w : Nat) (twist invTwist : BTree Nat) : Bool :=
  allLt w fun x =>
    let y := twist.get x
    let z := invTwist.get x
    Nat.blt y w && Nat.blt z w &&
    Nat.beq (invTwist.get y) x && Nat.beq (twist.get z) x &&
    (neq m 2 || neq y x)

private def horStepT (hor : BTree Nat) (x y : Nat) : Bool :=
  Nat.beq (hor.get (4 * x)) y ||
  Nat.beq (hor.get (4 * x + 1)) y ||
  Nat.beq (hor.get (4 * x + 2)) y ||
  Nat.beq (hor.get (4 * x + 3)) y

private def adjStepT (m w : Nat) (hor twist : BTree Nat) (u v : Nat) : Bool :=
  let lu := u / w; let xu := u % w
  let lv := v / w; let xv := v % w
  (Nat.beq lu lv && (horStepT hor xu xv || horStepT hor xv xu)) ||
  (Nat.beq (lu + 1) lv && Nat.beq xu xv) ||
  (Nat.beq (lv + 1) lu && Nat.beq xv xu) ||
  (Nat.beq (lu + 1) m && Nat.beq lv 0 && Nat.beq (twist.get xu) xv) ||
  (Nat.beq (lv + 1) m && Nat.beq lu 0 && Nat.beq (twist.get xv) xu)

private def alongStepT (m w : Nat) (twist : BTree Nat) (dc : BTree Bool) (u v : Nat) : Bool :=
  let lu := u / w; let xu := u % w
  let lv := v / w; let xv := v % w
  match Nat.beq lu 0 with
  | true =>
    match Nat.beq lv 0 with
    | true => Bool.beq (dc.get xu) (dc.get xv)
    | false =>
      match dc.get xu with
      | true => Nat.beq lv 1 && Nat.beq xu xv
      | false => Nat.beq (lv + 1) m && Nat.beq (twist.get xv) xu
  | false =>
    match Nat.beq lv 0 with
    | true =>
      match dc.get xv with
      | true => Nat.beq (lu + 1) m && Nat.beq (twist.get xu) xv
      | false => Nat.beq lu 1 && Nat.beq xv xu
    | false => true

private def incT (s : BTree Nat) (u v : Nat) : Bool :=
  Nat.beq (s.get u) v || Nat.beq (s.get v) u

private def covEdgeT (s0 s1 s2 : BTree Nat) (u v : Nat) : Bool :=
  incT s0 u v || incT s1 u v || incT s2 u v

private def checkOneCycleT (m w : Nat) (hor twist : BTree Nat)
    (vc vcInv sc : BTree Nat) (dc : BTree Bool) : Bool :=
  let n := m * w
  allLt n fun i =>
    let y := vc.get i
    let x := vcInv.get i
    let nxt := vc.get ((i + 1) % n)
    Nat.blt y n && Nat.blt x n &&
    Nat.beq (vcInv.get y) i && Nat.beq (vc.get x) i &&
    Nat.beq (sc.get y) nxt &&
    adjStepT m w hor twist y nxt &&
    alongStepT m w twist dc y nxt

private def checkVertexT (m w : Nat) (hor twist : BTree Nat)
    (s0 s1 s2 : BTree Nat) : Bool :=
  let n := m * w
  allLt n fun u =>
    let a0 := s0.get u; let a1 := s1.get u; let a2 := s2.get u
    let l := u / w; let x := u % w
    let vnb := match Nat.blt (l + 1) m with | true => (l + 1) * w + x | false => twist.get x
    neq a0 a1 && neq a0 a2 && neq a1 a2 &&
    neq (s1.get a0) u && neq (s2.get a0) u &&
    neq (s0.get a1) u && neq (s2.get a1) u &&
    neq (s0.get a2) u && neq (s1.get a2) u &&
    covEdgeT s0 s1 s2 u (l * w + hor.get (4 * x)) &&
    covEdgeT s0 s1 s2 u (l * w + hor.get (4 * x + 1)) &&
    covEdgeT s0 s1 s2 u (l * w + hor.get (4 * x + 2)) &&
    covEdgeT s0 s1 s2 u (l * w + hor.get (4 * x + 3)) &&
    covEdgeT s0 s1 s2 u vnb

def fastCheckTreeLayer (m w : Nat) (hor twist invTwist : BTree Nat) (cert : TreeLayerCert) : Bool :=
  Nat.ble 3 (m * w) &&
  checkTwistT m w twist invTwist &&
  checkOneCycleT m w hor twist cert.v0 cert.v0Inv cert.s0 cert.d0 &&
  checkOneCycleT m w hor twist cert.v1 cert.v1Inv cert.s1 cert.d1 &&
  checkOneCycleT m w hor twist cert.v2 cert.v2Inv cert.s2 cert.d2 &&
  checkVertexT m w hor twist cert.s0 cert.s1 cert.s2

private theorem horStepT_sound {w : Nat} {hor : BTree Nat} {x y : Fin w}
    (h : horStepT hor x.val y.val = true) : horAdjT w hor x y := by
  simp only [horStepT, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private theorem adjStepT_sound {m w : Nat} {hw : 0 < w} {hor twist : BTree Nat}
    (htw : ∀ x : Nat, x < w → twist.get x < w)
    {u v : Fin (m * w)} (h : adjStepT m w hor twist u.val v.val = true) :
    layeredAdj m w hw (horAdjT w hor) (twistFnT w twist hw) u v := by
  simp only [adjStepT, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with (((⟨hl, hh | hh⟩ | ⟨hl, hx⟩) | ⟨hl, hx⟩) | ⟨⟨hl, hv0⟩, ht⟩) | ⟨⟨hl, hu0⟩, ht⟩
  · exact Or.inl ⟨hl, Or.inl (horStepT_sound (x := ⟨u.val % w, Nat.mod_lt _ hw⟩) (y := ⟨v.val % w, Nat.mod_lt _ hw⟩) hh)⟩
  · exact Or.inl ⟨hl, Or.inr (horStepT_sound (x := ⟨v.val % w, Nat.mod_lt _ hw⟩) (y := ⟨u.val % w, Nat.mod_lt _ hw⟩) hh)⟩
  · exact Or.inr (Or.inl ⟨hl, Fin.ext hx⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hl, Fin.ext hx⟩))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hv0, Fin.ext ?_⟩)))
    change twist.get (u.val % w) % w = v.val % w
    rw [Nat.mod_eq_of_lt (htw _ (Nat.mod_lt _ hw)), ht]
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, hu0, Fin.ext ?_⟩)))
    change twist.get (v.val % w) % w = u.val % w
    rw [Nat.mod_eq_of_lt (htw _ (Nat.mod_lt _ hw)), ht]

private theorem alongStepT_sound {m w : Nat} {hw : 0 < w} {twist : BTree Nat} {dc : BTree Bool}
    (htw : ∀ x : Nat, x < w → twist.get x < w)
    {u v : Fin (m * w)} (h : alongStepT m w twist dc u.val v.val = true) :
    Mirror.Along m (twistFnT w twist hw) (fun x => dc.get x.val) (Mirror.pos hw u) (Mirror.pos hw v) := by
  dsimp only [alongStepT] at h
  dsimp only [Mirror.Along, Mirror.pos, Mirror.Straight, Mirror.Wrap]
  cases hu : Nat.beq (u.val / w) 0
  · have hu0 : ¬ (u.val / w = 0) := fun he => by rw [he] at hu; exact Bool.noConfusion hu
    simp only [hu] at h
    simp only [hu0, ↓reduceIte]
    cases hv : Nat.beq (v.val / w) 0
    · have hv0 : ¬ (v.val / w = 0) := fun he => by rw [he] at hv; exact Bool.noConfusion hv
      simp only [hv0, ↓reduceIte]
    · have hv0 : v.val / w = 0 := Nat.eq_of_beq_eq_true hv
      simp only [hv] at h
      simp only [hv0, ↓reduceIte]
      cases hd : dc.get (v.val % w)
      · simp only [hd, Bool.and_eq_true, Nat.beq_eq] at h
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨h.1.symm, Fin.ext h.2⟩
      · simp only [hd, Bool.and_eq_true, Nat.beq_eq] at h
        simp only [↓reduceIte]
        refine ⟨h.1, trivial, Fin.ext ?_⟩
        change twist.get (u.val % w) % w = v.val % w
        rw [Nat.mod_eq_of_lt (htw _ (Nat.mod_lt _ hw)), h.2]
  · have hu0 : u.val / w = 0 := Nat.eq_of_beq_eq_true hu
    simp only [hu] at h
    simp only [hu0, ↓reduceIte]
    cases hv : Nat.beq (v.val / w) 0
    · have hv0 : ¬ (v.val / w = 0) := fun he => by rw [he] at hv; exact Bool.noConfusion hv
      simp only [hv] at h
      simp only [hv0, ↓reduceIte]
      cases hd : dc.get (u.val % w)
      · simp only [hd, Bool.and_eq_true, Nat.beq_eq] at h
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨h.1, trivial, Fin.ext ?_⟩
        change twist.get (v.val % w) % w = u.val % w
        rw [Nat.mod_eq_of_lt (htw _ (Nat.mod_lt _ hw)), h.2]
      · simp only [hd, Bool.and_eq_true, Nat.beq_eq] at h
        simp only [↓reduceIte]
        exact ⟨h.1.symm, Fin.ext h.2⟩
    · have hv0 : v.val / w = 0 := Nat.eq_of_beq_eq_true hv
      simp only [hv] at h
      simp only [hv0, ↓reduceIte]
      exact eq_of_beq h

end FastMirror

/-- Soundness of `fastCheckTreeLayer`: pure primitive-`Nat.beq`/`Nat.blt` O(n log n) kernel verifier. -/
theorem fastCheckTreeLayer_sound {m w : Nat} (hm : 2 ≤ m) (hw : 0 < w)
    (hor twist invTwist : BTree Nat) (cert : TreeLayerCert)
    (h : FastMirror.fastCheckTreeLayer m w hor twist invTwist cert = true) :
    TransverseLayerDecomp m w hm hw (horAdjT w hor) (twistFnT w twist hw) := by
  let n := m * w
  simp only [FastMirror.fastCheckTreeLayer, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hn3b, htwb⟩, hc0⟩, hc1⟩, hc2⟩, hvx⟩
  have hn3 : 3 ≤ n := FastMirror.ble_true hn3b
  have hpos : 0 < n := by omega
  have htw_all := (allLt_iff w _).mp htwb
  have htw_lt : ∀ x : Nat, x < w → twist.get x < w := by
    intro x hx
    have h1 := htw_all x hx
    simp only [Bool.and_eq_true] at h1
    exact FastMirror.blt_true h1.1.1.1.1
  have htw_bij : IsBijective (twistFnT w twist hw) := by
    constructor
    · intro x y hxy
      have hv : twist.get x.val % w = twist.get y.val % w := congrArg Fin.val hxy
      rw [Nat.mod_eq_of_lt (htw_lt x.val x.isLt), Nat.mod_eq_of_lt (htw_lt y.val y.isLt)] at hv
      have hx1 := htw_all x.val x.isLt
      have hy1 := htw_all y.val y.isLt
      simp only [Bool.and_eq_true, Nat.beq_eq] at hx1 hy1
      apply Fin.ext
      rw [← hx1.1.1.2, hv, hy1.1.1.2]
    · intro y
      have hy1 := htw_all y.val y.isLt
      simp only [Bool.and_eq_true, Nat.beq_eq] at hy1
      refine ⟨⟨invTwist.get y.val, FastMirror.blt_true hy1.1.1.1.2⟩, Fin.ext ?_⟩
      change twist.get (invTwist.get y.val) % w = y.val
      rw [hy1.1.2, Nat.mod_eq_of_lt y.isLt]
  have htw_nofix : m = 2 → ∀ x : Fin w, twistFnT w twist hw x ≠ x := by
    intro hm2 x hxx
    have hx1 := htw_all x.val x.isLt
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hx1
    have hv : twist.get x.val % w = x.val := congrArg Fin.val hxx
    rw [Nat.mod_eq_of_lt (htw_lt x.val x.isLt)] at hv
    rcases hx1.2 with hne2 | hnex
    · exact FastMirror.neq_true hne2 hm2
    · exact FastMirror.neq_true hnex hv
  have cyc_info : ∀ (vc vcInv sc : BTree Nat) (dc : BTree Bool),
      FastMirror.checkOneCycleT m w hor twist vc vcInv sc dc = true →
      ∃ (f : Fin n → Fin n),
        IsBijective f ∧
        (∀ i : Fin n, (f i).val = vc.get i.val) ∧
        (∀ i : Fin n, sc.get (f i).val = (f (cycNext hpos i)).val) ∧
        (∀ i : Fin n, layeredAdj m w hw (horAdjT w hor) (twistFnT w twist hw) (f i) (f (cycNext hpos i))) ∧
        (∀ i : Fin n, Mirror.Along m (twistFnT w twist hw) (fun x => dc.get x.val)
          (Mirror.pos hw (f i)) (Mirror.pos hw (f (cycNext hpos i)))) := by
    intro vc vcInv sc dc hc
    have hall := (allLt_iff n _).mp hc
    have hlt : ∀ i : Nat, i < n → vc.get i < n := fun i hi => by
      have h1 := hall i hi; simp only [Bool.and_eq_true] at h1
      exact FastMirror.blt_true h1.1.1.1.1.1.1
    let f : Fin n → Fin n := fun i => ⟨vc.get i.val, hlt i.val i.isLt⟩
    refine ⟨f, ?_, fun _ => rfl, ?_, ?_, ?_⟩
    · constructor
      · intro i j hij
        have hi := hall i.val i.isLt; have hj := hall j.val j.isLt
        simp only [Bool.and_eq_true, Nat.beq_eq] at hi hj
        have hv : vc.get i.val = vc.get j.val := congrArg Fin.val hij
        apply Fin.ext; rw [← hi.1.1.1.1.2, hv, hj.1.1.1.1.2]
      · intro y
        have hy := hall y.val y.isLt
        simp only [Bool.and_eq_true, Nat.beq_eq] at hy
        exact ⟨⟨vcInv.get y.val, FastMirror.blt_true hy.1.1.1.1.1.2⟩, Fin.ext hy.1.1.1.2⟩
    · intro i
      have hi := hall i.val i.isLt
      simp only [Bool.and_eq_true, Nat.beq_eq] at hi
      exact hi.1.1.2
    · intro i
      have hi := hall i.val i.isLt
      simp only [Bool.and_eq_true] at hi
      exact FastMirror.adjStepT_sound htw_lt (u := f i) (v := f (cycNext hpos i)) hi.1.2
    · intro i
      have hi := hall i.val i.isLt
      simp only [Bool.and_eq_true] at hi
      exact FastMirror.alongStepT_sound htw_lt (u := f i) (v := f (cycNext hpos i)) hi.2
  obtain ⟨f0, hb0, _, hs0, hadj0, hal0⟩ := cyc_info cert.v0 cert.v0Inv cert.s0 cert.d0 hc0
  obtain ⟨f1, hb1, _, hs1, hadj1, hal1⟩ := cyc_info cert.v1 cert.v1Inv cert.s1 cert.d1 hc1
  obtain ⟨f2, hb2, _, hs2, hadj2, hal2⟩ := cyc_info cert.v2 cert.v2Inv cert.s2 cert.d2 hc2
  let cycf : Fin 3 → Fin n → Fin n := fun c =>
    match c.val with | 0 => f0 | 1 => f1 | _ => f2
  let scOf : Fin 3 → BTree Nat := fun c =>
    match c.val with | 0 => cert.s0 | 1 => cert.s1 | _ => cert.s2
  let dirf : Fin 3 → Fin w → Bool := fun c x =>
    match c.val with | 0 => cert.d0.get x.val | 1 => cert.d1.get x.val | _ => cert.d2.get x.val
  have hstep_s : ∀ (c : Fin 3) (i : Fin n),
      (scOf c).get (cycf c i).val = (cycf c (cycNext hpos i)).val := by
    intro c i
    have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases h3 c with rfl | rfl | rfl
    · exact hs0 i
    · exact hs1 i
    · exact hs2 i
  have hvx_all := (allLt_iff n _).mp hvx
  have hcov_one : ∀ (u v : Fin n),
      FastMirror.covEdgeT cert.s0 cert.s1 cert.s2 u.val v.val = true →
      ∃ (c : Fin 3) (i : Fin n), SameUndirEdge u v (cycf c i) (cycf c (cycNext hpos i)) := by
    intro u v hcov
    simp only [FastMirror.covEdgeT, FastMirror.incT, Bool.or_eq_true, Nat.beq_eq] at hcov
    rcases hcov with ((h | h) | (h | h)) | (h | h)
    · obtain ⟨i, hi⟩ := hb0.2 u
      refine ⟨⟨0, by decide⟩, i, Or.inl ⟨?_, Fin.ext ?_⟩⟩
      · exact hi.symm
      · change v.val = (f0 (cycNext hpos i)).val
        rw [← hs0 i, hi, h]
    · obtain ⟨i, hi⟩ := hb0.2 v
      refine ⟨⟨0, by decide⟩, i, Or.inr ⟨Fin.ext ?_, ?_⟩⟩
      · change u.val = (f0 (cycNext hpos i)).val
        rw [← hs0 i, hi, h]
      · exact hi.symm
    · obtain ⟨i, hi⟩ := hb1.2 u
      refine ⟨⟨1, by decide⟩, i, Or.inl ⟨?_, Fin.ext ?_⟩⟩
      · exact hi.symm
      · change v.val = (f1 (cycNext hpos i)).val
        rw [← hs1 i, hi, h]
    · obtain ⟨i, hi⟩ := hb1.2 v
      refine ⟨⟨1, by decide⟩, i, Or.inr ⟨Fin.ext ?_, ?_⟩⟩
      · change u.val = (f1 (cycNext hpos i)).val
        rw [← hs1 i, hi, h]
      · exact hi.symm
    · obtain ⟨i, hi⟩ := hb2.2 u
      refine ⟨⟨2, by decide⟩, i, Or.inl ⟨?_, Fin.ext ?_⟩⟩
      · exact hi.symm
      · change v.val = (f2 (cycNext hpos i)).val
        rw [← hs2 i, hi, h]
    · obtain ⟨i, hi⟩ := hb2.2 v
      refine ⟨⟨2, by decide⟩, i, Or.inr ⟨Fin.ext ?_, ?_⟩⟩
      · change u.val = (f2 (cycNext hpos i)).val
        rw [← hs2 i, hi, h]
      · exact hi.symm
  have hhor_cov : ∀ (u v : Fin n), (Mirror.pos hw u).1 = (Mirror.pos hw v).1 →
      horAdjT w hor (Mirror.pos hw u).2 (Mirror.pos hw v).2 →
      ∃ (c : Fin 3) (i : Fin n), SameUndirEdge u v (cycf c i) (cycf c (cycNext hpos i)) := by
    intro u v hl hh
    have hu := hvx_all u.val u.isLt
    simp only [Bool.and_eq_true] at hu
    have hv_eq : v.val = (u.val / w) * w + (v.val % w) := by
      have hdiv := (Nat.div_add_mod v.val w).symm
      have hl' : u.val / w = v.val / w := hl
      rw [hl', Nat.mul_comm]; exact hdiv
    rcases hh with h0 | h1 | h2 | h3
    · dsimp only [Mirror.pos] at h0
      apply hcov_one u v; rw [hv_eq, ← h0]; exact hu.1.1.1.1.2
    · dsimp only [Mirror.pos] at h1
      apply hcov_one u v; rw [hv_eq, ← h1]; exact hu.1.1.1.2
    · dsimp only [Mirror.pos] at h2
      apply hcov_one u v; rw [hv_eq, ← h2]; exact hu.1.1.2
    · dsimp only [Mirror.pos] at h3
      apply hcov_one u v; rw [hv_eq, ← h3]; exact hu.1.2
  have hvert_cov : ∀ (u v : Fin n),
      (Mirror.Straight (Mirror.pos hw u) (Mirror.pos hw v) ∨
       Mirror.Wrap m (twistFnT w twist hw) (Mirror.pos hw u) (Mirror.pos hw v)) →
      ∃ (c : Fin 3) (i : Fin n), SameUndirEdge u v (cycf c i) (cycf c (cycNext hpos i)) := by
    intro u v hst
    have hu := hvx_all u.val u.isLt
    simp only [Bool.and_eq_true] at hu
    apply hcov_one u v
    have hv_eq : v.val = match Nat.blt (u.val / w + 1) m with | true => (u.val / w + 1) * w + u.val % w | false => twist.get (u.val % w) := by
      rcases hst with ⟨hl, hx⟩ | ⟨hl, hv0, ht⟩
      · have hl' : u.val / w + 1 = v.val / w := hl
        have hlt : u.val / w + 1 < m := by
          have hvlt : v.val / w < m := (Nat.div_lt_iff_lt_mul hw).mpr v.isLt
          omega
        have hblt : Nat.blt (u.val / w + 1) m = true := Nat.blt_eq.mpr hlt
        simp only [hblt]
        have hdiv := (Nat.div_add_mod v.val w).symm
        have hx' : u.val % w = v.val % w := congrArg Fin.val hx
        rw [hl', hx', Nat.mul_comm]; exact hdiv
      · have hl' : u.val / w + 1 = m := hl
        have hblt : Nat.blt (u.val / w + 1) m = false := by
          cases hb : Nat.blt (u.val / w + 1) m
          · rfl
          · have := FastMirror.blt_true hb; omega
        simp only [hblt]
        have hdiv := (Nat.div_add_mod v.val w).symm
        have hv0' : v.val / w = 0 := hv0
        have ht' : twist.get (u.val % w) % w = v.val % w := congrArg Fin.val ht
        rw [Nat.mod_eq_of_lt (htw_lt _ (Nat.mod_lt _ hw))] at ht'
        rw [hv0', Nat.mul_zero, Nat.zero_add] at hdiv
        rw [ht']; exact hdiv
    rw [hv_eq]; exact hu.2
  refine ⟨{
    t_bij := htw_bij
    t_no_fix_two := htw_nofix
    decomp := {
      n_ge_three := hn3
      cyc := cycf
      is_ham := fun c => {
        n_ge_three := hn3
        bijective := by
          have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
          rcases h3 c with rfl | rfl | rfl
          · exact hb0
          · exact hb1
          · exact hb2
        step_adj := fun i => by
          have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
          rcases h3 c with rfl | rfl | rfl
          · exact hadj0 i
          · exact hadj1 i
          · exact hadj2 i
      }
      edge_disjoint := fun c1 c2 hne i j hsame => by
        let u := cycf c1 i
        have hu := hvx_all u.val u.isLt
        simp only [Bool.and_eq_true] at hu
        have h1 : (scOf c1).get u.val = (cycf c1 (cycNext hpos i)).val := hstep_s c1 i
        have h2 : (scOf c2).get (cycf c2 j).val = (cycf c2 (cycNext hpos j)).val := hstep_s c2 j
        have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
        rcases hsame with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have heq : (scOf c1).get u.val = (scOf c2).get u.val := by
            rw [h1, congrArg Fin.val e2, ← h2, ← congrArg Fin.val e1]
          rcases h3 c1 with rfl | rfl | rfl <;> rcases h3 c2 with rfl | rfl | rfl
          · exact hne rfl
          · exact FastMirror.neq_true hu.1.1.1.1.1.1.1.1.1.1.1.1.1 heq
          · exact FastMirror.neq_true hu.1.1.1.1.1.1.1.1.1.1.1.1.2 heq
          · exact FastMirror.neq_true hu.1.1.1.1.1.1.1.1.1.1.1.1.1 heq.symm
          · exact hne rfl
          · exact FastMirror.neq_true hu.1.1.1.1.1.1.1.1.1.1.1.2 heq
          · exact FastMirror.neq_true hu.1.1.1.1.1.1.1.1.1.1.1.1.2 heq.symm
          · exact FastMirror.neq_true hu.1.1.1.1.1.1.1.1.1.1.1.2 heq.symm
          · exact hne rfl
        · have heq : (scOf c2).get ((scOf c1).get u.val) = u.val := by
            rw [h1, congrArg Fin.val e2, h2, ← congrArg Fin.val e1]
          rcases h3 c1 with rfl | rfl | rfl <;> rcases h3 c2 with rfl | rfl | rfl
          · exact hne rfl
          · exact FastMirror.neq_true hu.1.1.1.1.1.1.1.1.1.1.2 heq
          · exact FastMirror.neq_true hu.1.1.1.1.1.1.1.1.1.2 heq
          · exact FastMirror.neq_true hu.1.1.1.1.1.1.1.1.2 heq
          · exact hne rfl
          · exact FastMirror.neq_true hu.1.1.1.1.1.1.1.2 heq
          · exact FastMirror.neq_true hu.1.1.1.1.1.1.2 heq
          · exact FastMirror.neq_true hu.1.1.1.1.1.2 heq
          · exact hne rfl
      edge_cover := fun u v hab => by
        rcases hab with ⟨hl, hh | hh⟩ | hs | hs | hw1 | hw2
        · exact hhor_cov u v hl hh
        · obtain ⟨c, i, hci⟩ := hhor_cov v u hl.symm hh
          exact ⟨c, i, SameUndirEdge.symm_pair hci⟩
        · exact hvert_cov u v (Or.inl hs)
        · obtain ⟨c, i, hci⟩ := hvert_cov v u (Or.inl hs)
          exact ⟨c, i, SameUndirEdge.symm_pair hci⟩
        · exact hvert_cov u v (Or.inr hw1)
        · obtain ⟨c, i, hci⟩ := hvert_cov v u (Or.inr hw2)
          exact ⟨c, i, SameUndirEdge.symm_pair hci⟩
    }
    dir := dirf
    transverse := fun c i => by
      have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      rcases h3 c with rfl | rfl | rfl
      · exact hal0 i
      · exact hal1 i
      · exact hal2 i
  }⟩

end AlspachSixReg
