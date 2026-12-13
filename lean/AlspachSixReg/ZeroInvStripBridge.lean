import AlspachSixReg.SpecGate
import AlspachSixReg.TwistedBundle
import AlspachSixReg.NoncyclicZeroInv
import AlspachSixReg.ZeroInvClosure

/-! Alternating strips with the actual closing translation. Lists execute tail first.
Verification for this delivery used static review and finite diagram checks. Lean elaboration was not run. -/

namespace AlspachSixReg.ZeroInv.StripBridge
open Closure

section Lists
variable {n : Nat} {adj : Fin n → Fin n → Prop} {F : Factors adj}

def Apart (q r : Square F) : Prop := ∀ ⦃x y⦄, q.border x y → ¬ r.border x y
def Protected (R : Fin n → Fin n → Prop) (qs : List (Square F)) : Prop :=
  ∀ q ∈ qs, ∀ ⦃x y⦄, R x y → ¬ q.border x y
theorem apart_of_indices (qs : List (Square F))
    (h : ∀ i j : Fin qs.length, i ≠ j → Apart (qs.get i) (qs.get j)) :
    qs.Pairwise Apart :=
  List.pairwise_iff_getElem.mpr (fun i j hi hj lt =>
    h ⟨i, hi⟩ ⟨j, hj⟩ (fun e => (Nat.ne_of_lt lt) (congrArg Fin.val e)))

private structure Batch (F : Factors adj) (qs : List (Square F)) where
  result : Factors adj
  seq : ∀ R, Protected R qs → SwitchSequence R F result
private noncomputable def run (F : Factors adj) :
    (qs : List (Square F)) → qs.Pairwise Apart → Batch F qs
  | [], _ => ⟨F, fun _ _ => .empty F⟩
  | q :: qs, h =>
    let d := List.pairwise_cons.mp h
    let t := run F qs d.2
    let r := q.afterSequence (t.seq q.border d.1)
    ⟨r.flip, fun R hr => .next (t.seq R (fun s hs => hr s (List.mem_cons_of_mem q hs)))
      r (fun {_ _} hxy => hr q List.mem_cons_self hxy)⟩

noncomputable def switchList (F : Factors adj) (qs : List (Square F))
    (h : qs.Pairwise Apart) : Factors adj := (run F qs h).result
theorem switchList_sequence (qs : List (Square F)) (h : qs.Pairwise Apart)
    (R : Fin n → Fin n → Prop) (hr : Protected R qs) :
    SwitchSequence R F (switchList F qs h) := (run F qs h).seq R hr
noncomputable def reservedSquare (q : Square F) (qs : List (Square F)) (h : qs.Pairwise Apart)
    (free : Protected q.border qs) : Square (switchList F qs h) :=
  q.afterSequence (switchList_sequence qs h q.border free)
theorem switchList_cons (q : Square F) (qs : List (Square F)) (h : (q :: qs).Pairwise Apart) :
    switchList F (q :: qs) h =
      (reservedSquare q qs (List.pairwise_cons.mp h).2 (List.pairwise_cons.mp h).1).flip := rfl

/-- A sequence that records the original square used at each step. -/
inductive Listed (F : Factors adj) : List (Square F) → Factors adj → Prop where
  | nil : Listed F [] F
  | next {qs : List (Square F)} {G : Factors adj} (q : Square F)
      (tail : Listed F qs G) (keep : SwitchSequence q.border F G) :
      Listed F (q :: qs) (q.afterSequence keep).flip
theorem switchList_from_seq {qs : List (Square F)} {G : Factors adj} (s : Listed F qs G) :
    ∀ h : qs.Pairwise Apart, switchList F qs h = G := by
  induction s with
  | nil => exact fun _ => rfl
  | @next _ G _ _ _ ih =>
    intro h
    have eq := ih (List.pairwise_cons.mp h).2
    subst G
    rfl

theorem switchList_onBorder {qs : List (Square F)} (h : qs.Pairwise Apart)
    {q : Square F} (hq : q ∈ qs) {x y : Fin n} (hit : q.border x y) (k : Fin 3) :
    (switchList F qs h).edge k x y ↔ q.flip.edge k x y := by
  induction qs with
  | nil => cases hq
  | cons s ss ih =>
    let d := List.pairwise_cons.mp h
    let r := reservedSquare s ss d.2 d.1
    rw [switchList_cons]
    rcases List.mem_cons.mp hq with eq | mem
    · subst q
      exact (r.onBorder (k := k) hit).trans
        (((switchList_sequence ss d.2 s.border d.1).preserves hit _).trans
          (s.onBorder (k := k) hit).symm)
    · exact (r.offBorder (fun e => d.1 q mem e hit)).trans (ih d.2 mem)
theorem switchList_offBorder {qs : List (Square F)} (h : qs.Pairwise Apart)
    {x y : Fin n} (free : ∀ q ∈ qs, ¬ q.border x y) (k : Fin 3) :
    (switchList F qs h).edge k x y ↔ F.edge k x y := by
  let R (u v : Fin n) := u = x ∧ v = y
  have hr : Protected R qs := by
    rintro q hq u v ⟨rfl, rfl⟩
    exact free q hq
  exact (switchList_sequence qs h R hr).preserves (x := x) (y := y) ⟨rfl, rfl⟩ k
theorem switchList_otherColour {qs : List (Square F)} (h : qs.Pairwise Apart) (k : Fin 3)
    (other : ∀ q ∈ qs, k ≠ q.red ∧ k ≠ q.blue) (x y : Fin n) :
    (switchList F qs h).edge k x y ↔ F.edge k x y := by
  by_cases ex : ∃ q ∈ qs, q.border x y
  · obtain ⟨q, hq, hit⟩ := ex
    exact (switchList_onBorder h hq hit k).trans
      (q.otherColour (other q hq).1 (other q hq).2 x y)
  · exact switchList_offBorder h (fun q hq hit => ex ⟨q, hq, hit⟩) k
theorem switchList_perm {qs rs : List (Square F)} (p : qs.Perm rs)
    (h : qs.Pairwise Apart) (j : rs.Pairwise Apart) : switchList F qs h = switchList F rs j := by
  have extF {U V : Factors adj} (e : U.edge = V.edge) : U = V := by
    cases U; cases V; cases e; rfl
  apply extF
  funext k x y
  apply propext
  by_cases ex : ∃ q ∈ qs, q.border x y
  · obtain ⟨q, m, hit⟩ := ex
    exact (switchList_onBorder h m hit k).trans (switchList_onBorder j (p.mem_iff.mp m) hit k).symm
  · exact (switchList_offBorder h (fun q m e => ex ⟨q, m, e⟩) k).trans
      (switchList_offBorder j (fun q m e => ex ⟨q, p.mem_iff.mpr m, e⟩) k).symm

private def rails (q : Square F) (x y : Fin n) : Prop :=
  SameUndirEdge x y q.a q.b ∨ SameUndirEdge x y q.d q.c
private theorem railFacts (q : Square F) {x y : Fin n} (e : rails q x y) :
    q.border x y ∧ F.edge q.red x y := by
  rcases e with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  all_goals constructor
  all_goals first | exact q.ab | exact q.cd | exact (F.regular _).symm q.ab
                  | exact (F.regular _).symm q.cd | simp [Square.border]
private theorem blueOn (q : Square F) {x y : Fin n} (hit : q.border x y) :
    q.flip.edge q.blue x y ↔ F.edge q.red x y := by
  have h := q.onBorder (k := q.blue) hit
  change q.flip.edge q.blue x y ↔ F.edge (if q.blue = q.red then q.blue else if q.blue = q.blue then q.red else q.blue) x y at h
  rw [ite_eq_right q.different.symm, ite_eq_left rfl] at h
  exact h
private theorem railsOrSides (q : Square F) {x y} (h : q.border x y) :
    rails q x y ∨ SameUndirEdge x y q.a q.d ∨ SameUndirEdge x y q.b q.c := by
  unfold Square.border at h
  unfold rails SameUndirEdge
  grind
private theorem blueRails (q : Square F) {x y} (h : q.border x y) :
    q.flip.edge q.blue x y ↔ rails q x y := by
  refine (blueOn q h).trans ⟨fun e => ?_, fun r => (railFacts q r).2⟩
  rcases railsOrSides q h with r | side
  · exact r
  · refine False.elim (q.different (F.unique e ?_))
    rcases side with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (F.regular _).symm q.da
    · exact q.da
    · exact q.bc
    · exact (F.regular _).symm q.bc
private theorem forwardBorder (q : Square F) (f : Fin n → Fin n) (long : ∀ x, f (f x) ≠ x)
    (l : f q.a = q.d) (r : f q.b = q.c) (x : Fin n) (e : F.edge q.blue x (f x)) :
    q.border x (f x) ↔ x = q.a ∨ x = q.b := by
  constructor
  · intro hit
    rcases railsOrSides q hit with h | h
    · exact False.elim (q.different (F.unique (railFacts q h).2 e))
    · have hl := long q.a
      have hr := long q.b
      unfold SameUndirEdge at h
      grind
  · rintro (rfl | rfl)
    · rw [l]; exact Or.inl ⟨Or.inl rfl, Or.inr rfl⟩
    · rw [r]; exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
end Lists

theorem mapWalk {X Y : Type} {E : X → X → Prop} {R : Y → Y → Prop} (f : X → Y)
    (step : ∀ ⦃u v⦄, E u v → Walk R (f u) (f v)) {x y} (w : Walk E x y) :
    Walk R (f x) (f y) := by
  induction w with
  | stay => exact .stay _
  | edge e => exact step e
  | back _ h => exact .back h
  | join _ _ h j => exact .join h j
def Sym {X : Type} (E : X → X → Prop) (x y : X) := E x y ∨ E y x

section Geometry
open Vertical
variable {P O : Type} {w : P → Nat} {d : Nat}

structure Tile {P : Type} (w : P → Nat) (d : Nat) where
  p : P
  (i j : Fin d)
  (u v : Fin (w p + 1))
  up : i.val + 1 = j.val
  along : u.val + 1 = v.val
  sel : Strip.selected (w p) i.val u.val
abbrev Tile.ll (t : Tile w d) : Vertex P O w d := (t.i, .path t.p t.u)
abbrev Tile.lr (t : Tile w d) : Vertex P O w d := (t.i, .path t.p t.v)
abbrev Tile.ul (t : Tile w d) : Vertex P O w d := (t.j, .path t.p t.u)
abbrev Tile.ur (t : Tile w d) : Vertex P O w d := (t.j, .path t.p t.v)
private theorem Tile.room (t : Tile w d) : t.i.val + 1 < d := by rw [t.up]; exact t.j.isLt
private def cap (t : Tile w d) (x y : Vertex P O w d) :=
  (x = t.ll ∧ y = t.lr) ∨ (x = t.ul ∧ y = t.ur)
private def taken (x : Vertex P O w d) : Prop :=
  x.1.val + 1 < d ∧ match x.2 with
    | .path p s => Strip.covered (w p) x.1.val s.val
    | .off _ => False
private theorem taken_iff (x : Vertex P O w d) :
    taken x ↔ ∃ t : Tile w d, x = t.ll ∨ x = t.lr := by
  constructor
  · obtain ⟨i, z⟩ := x
    cases z with
    | off _ => exact fun h => False.elim h.2
    | path p s =>
      rintro ⟨hi, k, hs, e⟩
      have bound := hs.1
      let u : Fin (w p + 1) := ⟨k, by omega⟩
      let v : Fin (w p + 1) := ⟨k + 1, by omega⟩
      let t : Tile w d := ⟨p, i, ⟨i.val + 1, hi⟩, u, v, rfl, rfl, hs⟩
      rcases e with e | e
      · have es : s = u := Fin.ext e
        exact ⟨t, Or.inl (Prod.ext rfl (congrArg (Label.path p) es))⟩
      · have es : s = v := Fin.ext e
        exact ⟨t, Or.inr (Prod.ext rfl (congrArg (Label.path p) es))⟩
  · rintro ⟨t, e | e⟩
    · rw [e]; exact ⟨t.room, t.u.val, t.sel, Or.inl rfl⟩
    · rw [e]; exact ⟨t.room, t.u.val, t.sel, Or.inr t.along.symm⟩

private def Up (tw : Label P O w → Label P O w) (x y : Vertex P O w d) :=
  (x.1.val + 1 = y.1.val ∧ x.2 = y.2) ∨ wrapEdge tw x y
def Diagram (tw : Label P O w → Label P O w) (x y : Vertex P O w d) :=
  Interior w d x y ∨ wrapEdge tw x y
private theorem arcView {m : Nat} {x y : Nat × Nat} (e : Strip.Arc d m x y) :
    (∃ i, i + 1 < d ∧ Strip.selected m i x.2 ∧ x.2 + 1 = y.2 ∧
      x.1 = y.1 ∧ (x.1 = i ∨ x.1 = i + 1)) ∨
    (x.1 + 1 = y.1 ∧ x.2 = y.2 ∧ ¬ Strip.covered m x.1 x.2) := by
  cases e with
  | @lower i _ h s => exact .inl ⟨i, h, s, rfl, rfl, .inl rfl⟩
  | @upper i _ h s => exact .inl ⟨i, h, s, rfl, rfl, .inr rfl⟩
  | straight _ _ h => exact .inr ⟨rfl, rfl, h⟩
private theorem diagramView (tw : Label P O w → Label P O w) (x y : Vertex P O w d) :
    Diagram tw x y ↔ (∃ t, cap t x y) ∨ (Up tw x y ∧ ¬ taken x) := by
  constructor
  · rintro (e | wr)
    · cases e with
      | straight _ _ _ h => exact .inr ⟨.inl ⟨h, rfl⟩, fun ht => ht.2⟩
      | path p i j s v e =>
        rcases arcView e with ⟨k, hk, sel, sv, ij, pos⟩ | ⟨ij, sv, free⟩
        · have layer : i = j := Fin.ext ij
          subst j
          let t : Tile w d := ⟨p, ⟨k, by omega⟩, ⟨k + 1, hk⟩, s, v, rfl, sv, sel⟩
          rcases pos with e | e
          · exact .inl ⟨t, .inl ⟨Prod.ext (Fin.ext e) rfl, Prod.ext (Fin.ext e) rfl⟩⟩
          · exact .inl ⟨t, .inr ⟨Prod.ext (Fin.ext e) rfl, Prod.ext (Fin.ext e) rfl⟩⟩
        · exact .inr ⟨.inl ⟨ij, congrArg (Vertical.Label.path p) (Fin.ext sv)⟩, fun h => free h.2⟩
    · exact .inr ⟨.inr wr, fun h => (Nat.ne_of_lt h.1) wr.1⟩
  · rintro (⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨step, free⟩)
    · apply Or.inl
      apply Interior.path
      rw [← t.along]
      exact .lower t.room t.sel
    · apply Or.inl
      apply Interior.path
      rw [← t.up, ← t.along]
      exact .upper t.room t.sel
    · rcases step with ⟨ij, zz⟩ | wr
      · obtain ⟨i, z⟩ := x
        obtain ⟨j, z'⟩ := y
        change z = z' at zz
        subst z'
        change i.val + 1 = j.val at ij
        have room : i.val + 1 < d := by rw [ij]; exact j.isLt
        cases z with
        | off o => exact .inl (.straight o i j ij)
        | path p s =>
          apply Or.inl
          apply Interior.path
          rw [← ij]
          exact .straight room (Nat.le_of_lt_succ s.isLt) (fun h => free ⟨room, h⟩)
      · exact .inr wr
end Geometry

section Chart
open Vertical
variable {A : FinAbelianGroup} {S : SixRegCayley A} {a : Fin A.order}
variable {P O : Type} {w : P → Nat} {L : LayerChart A S a}

structure Columns (L : LayerChart A S a) (w : P → Nat) (O : Type) where
  cols : Label P O w → HLabel A S a
  bij : IsBijective cols
  twist : Label P O w → Label P O w
  shift : ∀ z, (cols (twist z)).val = A.add (cols z).val (multiple A a L.d)
def Columns.point (C : Columns L w O) (x : Vertex P O w L.d) : Fin A.order :=
  embedLayer (C.cols x.2, x.1)
theorem Columns.pointBij (C : Columns L w O) : IsBijective C.point := by
  constructor
  · rintro ⟨i, z⟩ ⟨j, s⟩ h
    have e := L.bijective.1 (C.cols z, i) (C.cols s, j) h
    exact Prod.ext (congrArg Prod.snd e) (C.bij.1 z s (congrArg Prod.fst e))
  · intro x
    obtain ⟨⟨h, i⟩, hi⟩ := L.bijective.2 x
    obtain ⟨z, rfl⟩ := C.bij.2 h
    exact ⟨(i, z), hi⟩
private theorem up_sound (C : Columns L w O) {x y : Vertex P O w L.d} (u : Up C.twist x y) :
    A.add (C.point x) a = C.point y := by
  obtain ⟨i, z⟩ := x
  obtain ⟨j, s⟩ := y
  rcases u with ⟨ij, hs⟩ | ⟨last, zero, hs⟩
  · change z = s at hs
    subst s
    change i.val + 1 = j.val at ij
    have h : i.val + 1 < L.d := by rw [ij]; exact j.isLt
    exact (L.forward (C.cols z) i h).trans
      (congrArg (fun k : Fin L.d => embedLayer (C.cols z, k)) (Fin.ext ij))
  · change C.twist z = s at hs
    subst s
    change i.val + 1 = L.d at last
    change j.val = 0 at zero
    change A.add (layerVertex A a (C.cols z).val i.val) a =
      layerVertex A a (C.cols (C.twist z)).val j.val
    rw [show i.val = L.d - 1 by omega, zero, C.shift]
    exact L.wrap (C.cols z)
private theorem up_iff (C : Columns L w O) (x y : Vertex P O w L.d) :
    Up C.twist x y ↔ A.add (C.point x) a = C.point y := by
  refine ⟨up_sound C, fun e => ?_⟩
  have ex : ∃ v, Up C.twist x v := by
    by_cases h : x.1.val + 1 < L.d
    · exact ⟨(⟨_, h⟩, x.2), .inl ⟨rfl, rfl⟩⟩
    · have lt := x.1.isLt
      exact ⟨(⟨0, L.positive⟩, C.twist x.2), .inr ⟨by omega, rfl, rfl⟩⟩
  obtain ⟨v, h⟩ := ex
  exact (C.pointBij.1 v y ((up_sound C h).symm.trans e)) ▸ h

variable {F : Factors (CayleyAdj A S.gens)}
structure Fits (C : Columns L w O) (k : Fin 3) (q : Square F) (t : Tile w L.d) : Prop where
  blue : q.blue = k
  ll : q.a = C.point t.ll
  lr : q.b = C.point t.lr
  ur : q.c = C.point t.ur
  ul : q.d = C.point t.ul
structure StripList (C : Columns L w O) (k : Fin 3) (qs : List (Square F)) : Prop where
  base : ∀ x y, F.edge k x y ↔ directionEdge A a x y
  placed : ∀ q ∈ qs, ∃ t, Fits C k q t
  full : ∀ t, ∃ q ∈ qs, Fits C k q t

theorem horizontalBase (D : Directions A S) {i b c : Fin 3} (bi : b ≠ i) (ci : c ≠ i)
    (bc : b ≠ c) (M : LayerChart A S (D.dir i)) (o : Fin M.d → HLabel A S (D.dir i))
    (x y : Fin A.order) :
    (horizontalSquares D bi ci bc M o).edge i x y ↔ directionEdge A (D.dir i) x y :=
  (directionSquare D b c bc (embedLayer (o (M.layer x), M.layer x))).otherColour bi.symm ci.symm x y
private theorem fitsRails {C : Columns L w O} {k : Fin 3} {q : Square F} {t : Tile w L.d}
    (h : Fits C k q t) (x y : Vertex P O w L.d) :
    rails q (C.point x) (C.point y) ↔ Sym (cap t) x y := by
  have inj (u v : Vertex P O w L.d) : C.point u = C.point v ↔ u = v :=
    ⟨C.pointBij.1 u v, congrArg C.point⟩
  simp only [rails, SameUndirEdge, h.ll, h.lr, h.ur, h.ul, inj, Sym, cap] <;> grind

theorem strip_edge_iff {C : Columns L w O} {k : Fin 3} {qs : List (Square F)}
    (B : StripList C k qs) (h : qs.Pairwise Apart) (x y : Vertex P O w L.d) :
    (switchList F qs h).edge k (C.point x) (C.point y) ↔ Sym (Diagram C.twist) x y := by
  let f (v : Fin A.order) := A.add v a
  have long (v : Fin A.order) : f (f v) ≠ v := by
    intro short
    have one {u} (e : F.edge k v u) : u = f v := by
      rcases (B.base v u).mp e with eq | eq
      · exact eq.symm
      · exact A.add_right_cancel (eq.trans short.symm)
    obtain ⟨l, r, ne, row⟩ := (F.regular k).degree v
    exact ne ((one ((row l).mpr (.inl rfl))).trans (one ((row r).mpr (.inr rfl))).symm)
  have tail {u v : Vertex P O w L.d} (s : Up C.twist u v) {q : Square F} {t : Tile w L.d}
      (g : Fits C k q t) : q.border (C.point u) (C.point v) ↔ u = t.ll ∨ u = t.lr := by
    have left : f q.a = q.d := by
      rw [g.ll, g.ul]; exact up_sound C (x := t.ll) (y := t.ul) (.inl ⟨t.up, rfl⟩)
    have right : f q.b = q.c := by
      rw [g.lr, g.ur]; exact up_sound C (x := t.lr) (y := t.ur) (.inl ⟨t.up, rfl⟩)
    have old : F.edge q.blue (C.point u) (f (C.point u)) := by
      rw [g.blue]; exact (B.base _ _).mpr (.inl rfl)
    have b := forwardBorder q f long left right (C.point u) old
    have uv : f (C.point u) = C.point v := up_sound C s
    rw [uv, g.ll, g.lr] at b
    exact b.trans (or_congr ⟨C.pointBij.1 _ _, congrArg C.point⟩ ⟨C.pointBij.1 _ _, congrArg C.point⟩)
  have hit {u v : Vertex P O w L.d} (s : Up C.twist u v) :
      (∃ q ∈ qs, q.border (C.point u) (C.point v)) ↔ taken u := by
    rw [taken_iff]
    constructor
    · rintro ⟨q, m, e⟩
      obtain ⟨t, g⟩ := B.placed q m
      exact ⟨t, (tail s g).mp e⟩
    · rintro ⟨t, e⟩
      obtain ⟨q, m, g⟩ := B.full t
      exact ⟨q, m, (tail s g).mpr e⟩
  have uncut {u v : Vertex P O w L.d} (uv : f (C.point u) = C.point v)
      (free : ¬ ∃ q ∈ qs, q.border (C.point u) (C.point v)) : Diagram C.twist u v := by
    have s := (up_iff C u v).mpr uv
    exact (diagramView _ _ _).mpr (.inr ⟨s, fun t => free ((hit s).mpr t)⟩)
  have addEdge {u v : Vertex P O w L.d} (e : Diagram C.twist u v) :
      (switchList F qs h).edge k (C.point u) (C.point v) := by
    rcases (diagramView _ _ _).mp e with ⟨t, capEdge⟩ | ⟨s, free⟩
    · obtain ⟨q, m, g⟩ := B.full t
      have r := (fitsRails g u v).mpr (.inl capEdge)
      have b := (railFacts q r).1
      rw [← g.blue]
      exact (switchList_onBorder h m b _).mpr ((blueRails q b).mpr r)
    · exact (switchList_offBorder h (fun q m b => free ((hit s).mp ⟨q, m, b⟩)) k).mpr
        ((B.base _ _).mpr (.inl (up_sound C s)))
  constructor
  · intro e
    by_cases ex : ∃ q ∈ qs, q.border (C.point x) (C.point y)
    · obtain ⟨q, m, br⟩ := ex
      obtain ⟨t, g⟩ := B.placed q m
      have e' := (switchList_onBorder h m br k).mp e
      rw [← g.blue] at e'
      rcases (fitsRails g x y).mp ((blueRails q br).mp e') with l | r
      · exact .inl ((diagramView _ _ _).mpr (.inl ⟨t, l⟩))
      · exact .inr ((diagramView _ _ _).mpr (.inl ⟨t, r⟩))
    · have old := (switchList_offBorder h (fun q m br => ex ⟨q, m, br⟩) k).mp e
      rcases (B.base _ _).mp old with l | r
      · exact .inl (uncut l ex)
      · exact .inr (uncut r (fun ⟨q, m, br⟩ => ex ⟨q, m, Or.symm br⟩))
  · exact fun e => e.elim addEdge (fun r => ((switchList F qs h).regular k).symm (addEdge r))

private theorem walkChart {X Y : Type} {E : Y → Y → Prop} {R : X → X → Prop}
    (f : X → Y) (bij : IsBijective f) (edges : ∀ x y, E (f x) (f y) ↔ Sym R x y) (x y : X) :
    Walk E (f x) (f y) ↔ Walk R x y := by
  have lift {u v} (p : Walk E u v) : ∀ i j, f i = u → f j = v → Walk R i j := by
    induction p with
    | stay =>
      intro i j e h
      cases bij.1 i j (e.trans h.symm)
      exact .stay _
    | edge e =>
      rintro i j rfl rfl
      exact ((edges i j).mp e).elim Walk.edge (fun r => .back (.edge r))
    | back _ ih => exact fun i j l r => .back (ih j i r l)
    | @join _ m _ _ _ ih ij =>
      obtain ⟨t, ht⟩ := bij.2 m
      exact fun i j l r => .join (ih i t l ht) (ij t j ht r)
  exact ⟨fun e => lift e x y rfl rfl, mapWalk f (fun {u v} e => .edge ((edges u v).mpr (.inl e)))⟩

def Boundary {d : Nat} (tw : Label P O w → Label P O w) (i j : Used P O w d) : Prop :=
  ∃ u v, index u = i ∧ index v = j ∧ wrapEdge tw u v
theorem strip_walk_iff {C : Columns L w O} {k : Fin 3} {qs : List (Square F)}
    (B : StripList C k qs) (h : qs.Pairwise Apart) (hd : 2 ≤ L.d)
    (even : ∀ p, w p % 2 = 0) (x y : Vertex P O w L.d) :
    Walk ((switchList F qs h).edge k) (C.point x) (C.point y) ↔
      Walk (Boundary C.twist) (index x) (index y) :=
  (walkChart C.point C.pointBij (strip_edge_iff B h) x y).trans (wrappedPieces hd even C.twist x y)
theorem boundary_iff {d : Nat} (hd : 0 < d) (tw : Label P O w → Label P O w) (i j : Used P O w d) :
    Boundary tw i j ↔ ∃ z : Label P O w,
      index ((⟨d - 1, by omega⟩, z) : Vertex P O w d) = i ∧
      index ((⟨0, hd⟩, tw z) : Vertex P O w d) = j := by
  constructor
  · rintro ⟨⟨u, z⟩, ⟨v, s⟩, l, r, last, zero, hs⟩
    change u.val + 1 = d at last
    change v.val = 0 at zero
    change tw z = s at hs
    have hu : u = ⟨d - 1, by omega⟩ := Fin.ext (show u.val = d - 1 by omega)
    have hv : v = ⟨0, hd⟩ := Fin.ext zero
    exact ⟨z, by simpa only [hu] using l, by simpa only [hv, ← hs] using r⟩
  · rintro ⟨z, l, r⟩
    exact ⟨_, _, l, r, show d - 1 + 1 = d by omega, rfl, rfl⟩
theorem top_piece {d : Nat} (hd : 2 ≤ d) (p : P) (s : Fin (w p + 1)) :
    piece ((⟨d - 1, by omega⟩, .path p s) : Vertex P O w d) =
      .inl (p, Strip.endClass .top (w p) (d % 2) s.val) := by
  have parity : (d - 2) % 2 = (d % 2) % 2 := by omega
  simpa only [piece, Strip.component, ite_eq_right (show d - 1 ≠ 0 by omega),
    ite_eq_left (show d - 1 + 1 = d by omega)] using
    congrArg (fun c => (Sum.inl (p, c) : Sum (P × Strip.Component) O))
      (Strip.end_parity .top parity (w p) s.val)
end Chart

/-- Each step between marks lifts to a path, and every vertex reaches its assigned mark. -/
structure ReturnMap {X I : Type} (E : X → X → Prop) (next : I → I) where
  name : X → I
  mark : I → X
  approach : ∀ x, Walk E x (mark (name x))
  project : ∀ {x y}, E x y → Walk (fun i j => next i = j) (name x) (name y)
  trace : ∀ i, Walk E (mark i) (mark (next i))
theorem ReturnMap.walks {X I : Type} {E : X → X → Prop} {next : I → I}
    (T : ReturnMap E next) (x y : X) :
    Walk E x y ↔ Walk (fun i j => next i = j) (T.name x) (T.name y) := by
  refine ⟨mapWalk T.name (fun {_ _} e => T.project e), fun w => ?_⟩
  have lift {i j} (e : next i = j) : Walk E (T.mark i) (T.mark j) := e ▸ T.trace i
  exact .join (T.approach x) (.join (mapWalk T.mark (fun {_ _} e => lift e) w) (.back (T.approach y)))
theorem ReturnMap.two {X : Type} {E : X → X → Prop} {r : Nat} {l : Fin r}
    (T : ReturnMap E (Vertical.twoReturn l)) (pos : 0 < l.val) (x y : X) :
    Walk E x y ↔ ((0 < (T.name x).val ∧ (T.name x).val ≤ l.val) ↔
      (0 < (T.name y).val ∧ (T.name y).val ≤ l.val)) :=
  (T.walks x y).trans (Vertical.twoReturnComponents l pos _ _)
theorem ReturnMap.three {X : Type} {E : X → X → Prop} {r : Nat} {s l : Fin r}
    (T : ReturnMap E (Vertical.threeReturn s l)) (pos : 0 < s.val) (sl : s.val < l.val)
    (x y : X) : Walk E x y := (T.walks x y).mpr (Vertical.threeReturnConnected s l pos sl _ _)
theorem ReturnMap.caps {X : Type} {E : X → X → Prop} {nx py : Fin 3 → Fin 3}
    (T : ReturnMap E (Strip.capStep nx py)) (i : Fin 3) :
    Walk E (T.mark (.bottomX i)) (T.mark (.bottomX (nx (py i)))) := by
  rw [← Strip.cap_return nx py i]
  exact .join (T.trace _) (.join (T.trace _) (.join (T.trace _) (T.trace _)))

private theorem walkCongr {X : Type} {E R : X → X → Prop} (h : ∀ x y, E x y ↔ R x y) (x y : X) :
    Walk E x y ↔ Walk R x y :=
  ⟨mapWalk id (fun {_ _} e => .edge ((h _ _).mp e)), mapWalk id (fun {_ _} e => .edge ((h _ _).mpr e))⟩
private theorem unionWalk {X : Type} {E R : X → X → Prop} (T : X → X → Prop)
    (h : ∀ x y, Walk E x y ↔ Walk R x y) (x y : X) :
    Walk (fun u v => E u v ∨ T u v) x y ↔ Walk (fun u v => R u v ∨ T u v) x y := by
  have lift {M N : X → X → Prop} (f : ∀ u v, Walk M u v → Walk N u v)
      {u v} (p : Walk (fun i j => M i j ∨ T i j) u v) : Walk (fun i j => N i j ∨ T i j) u v := by
    refine mapWalk id (fun {i j} e => ?_) p
    rcases e with e | e
    · exact mapWalk (E := N) id (fun {_ _} t => Walk.edge (Or.inl t)) (f i j (.edge e))
    · exact .edge (.inr e)
  exact ⟨lift (fun u v => (h u v).mp), lift (fun u v => (h u v).mpr)⟩

section Horizontal
variable {n : Nat} {adj : Fin n → Fin n → Prop} {F : Factors adj} {k : Fin 3}

def Links (F : Factors adj) (k : Fin 3) : List (Square F) → Fin n → Fin n → Prop
  | [] => F.edge k
  | q :: qs => if q.red = k then fun x y => Links F k qs x y ∨ (x = q.a ∧ y = q.c)
                else Links F k qs
def Parallel (G : Factors adj) (k : Fin 3) (a b d c : Fin n) : Prop :=
  ∃ f : Fin n → Fin n, Function.Injective f ∧ (∀ x, f (f x) ≠ x) ∧
    (∀ x, G.edge k x (f x)) ∧ f a = b ∧ f d = c
inductive HorizontalPlan (F : Factors adj) (k : Fin 3) : List (Square F) → Prop where
  | nil : HorizontalPlan F k []
  | pass {q : Square F} {qs : List (Square F)} : HorizontalPlan F k qs →
      k ≠ q.red → k ≠ q.blue → HorizontalPlan F k (q :: qs)
  | link {q : Square F} {qs : List (Square F)} : HorizontalPlan F k qs → q.red = k →
      ((¬ Walk (Links F k qs) q.a q.c) ∨
        ∀ h : qs.Pairwise Apart, Parallel (switchList F qs h) k q.a q.b q.d q.c) →
      HorizontalPlan F k (q :: qs)

/-- Contract the original horizontal components, retaining the links of the selected colour. -/
theorem layer_links {I : Type} (lab : Fin n → I) (onto : ∀ i, ∃ u, lab u = i)
    (parts : ∀ u v, Walk (F.edge k) u v ↔ lab u = lab v) (qs : List (Square F)) (x y : Fin n) :
    Walk (Links F k qs) x y ↔ Walk (fun i j => ∃ q ∈ qs,
      q.red = k ∧ lab q.a = i ∧ lab q.c = j) (lab x) (lab y) := by
  have edges (u v : Fin n) : Links F k qs u v ↔
      F.edge k u v ∨ ∃ q ∈ qs, q.red = k ∧ u = q.a ∧ v = q.c := by
    induction qs with
    | nil => simp [Links]
    | cons q qs ih =>
      by_cases c : q.red = k <;> simp [Links, c, ih, List.mem_cons] <;> grind
  refine (walkCongr edges x y).trans ((restore_edges lab onto (F.edge k)
    (fun u v => ∃ q ∈ qs, q.red = k ∧ u = q.a ∧ v = q.c) parts x y).trans ?_)
  apply walkCongr
  intro i j
  constructor
  · rintro ⟨u, v, l, r, q, m, c, rfl, rfl⟩; exact ⟨q, m, c, l, r⟩
  · rintro ⟨q, m, c, l, r⟩; exact ⟨q.a, q.c, l, r, q, m, c, rfl, rfl⟩
theorem horizontal_walk {qs : List (Square F)} (H : HorizontalPlan F k qs) :
    ∀ (h : qs.Pairwise Apart) x y, Walk ((switchList F qs h).edge k) x y ↔ Walk (Links F k qs) x y := by
  induction H with
  | nil => exact fun _ _ _ => Iff.rfl
  | @pass q qs _ kr kb ih =>
    intro h x y
    let d := List.pairwise_cons.mp h
    let r := reservedSquare q qs d.2 d.1
    rw [switchList_cons, Links, ite_eq_right kr.symm]
    exact (walkCongr (r.otherColour kr kb) x y).trans (ih d.2 x y)
  | @link q qs _ col good ih =>
    intro h x y
    let d := List.pairwise_cons.mp h
    let r := reservedSquare q qs d.2 d.1
    let T (u v : Fin n) := u = q.a ∧ v = q.c
    have step : Walk (r.flip.edge k) x y ↔
        Walk (fun u v => (switchList F qs d.2).edge k u v ∨ T u v) x y := by
      rcases good with sep | aligned
      · have ne := fun p => sep ((ih d.2 q.a q.c).mp p)
        rw [← col] at ne ⊢
        exact r.joinsComponents ne x y
      · obtain ⟨f, inj, long, edges, ab, dc⟩ := aligned d.2
        rw [← col] at edges ⊢
        exact r.parallelArcs f inj long edges ab dc x y
    rw [switchList_cons, Links, ite_eq_left col]
    exact step.trans (unionWalk T (ih d.2) x y)

/-- The two marked darts persist when a later join replaces an unmarked dart by a path. -/
inductive Marks {V : Type} (e f : V × V) : List (V × V) → Prop where
  | join (a b c d : V) (p s : List V) : e ∈ Switch.darts b p a → Switch.turn f ∈ Switch.darts d s c →
      Marks e f (Switch.darts b (p ++ a :: c :: (s.reverse ++ [d])) b)
  | splice (pre post path : List (V × V)) (cut : V × V) :
      Marks e f (pre ++ cut :: post) → e ≠ cut → f ≠ cut → Marks e f (pre ++ path ++ post)
theorem Marks.mem {V : Type} {e f : V × V} {es} (m : Marks e f es) : e ∈ es ∧ f ∈ es := by
  induction m with
  | join a b c d p s l r => exact Switch.join_coherence a b c d p s e f l r
  | splice pre post path cut _ l r ih =>
    exact Switch.splice_preserves_marks e f cut pre post path l r ih.1 ih.2
theorem parallel_of_marks (q : Square F) (f : Fin n → Fin n) (inj : Function.Injective f)
    (long : ∀ x, f (f x) ≠ x) (step : ∀ x, F.edge q.red x (f x)) {es}
    (marks : Marks (q.a, q.b) (q.d, q.c) es) (dir : ∀ e ∈ es, f e.1 = e.2) :
    Parallel F q.red q.a q.b q.d q.c := ⟨f, inj, long, step, dir _ marks.mem.1, dir _ marks.mem.2⟩

inductive Finish (q : Square F) : Prop where
  | word (hn : 3 ≤ n) (p s : List (Fin n))
      (allVerts : (Switch.segment q.b p q.d ++ Switch.segment q.c s q.a).Perm (List.finRange n))
      (lo : ∀ e ∈ Switch.darts q.b p q.d, F.edge q.red e.1 e.2)
      (hi : ∀ e ∈ Switch.darts q.c s q.a, F.edge q.red e.1 e.2) : Finish q
  | parallel : Parallel F q.red q.a q.b q.d q.c → (∀ x y, Walk (F.edge q.red) x y) → Finish q
theorem finish_red (q : Square F) (coh : Finish q) (x y : Fin n) : Walk (q.flip.edge q.red) x y := by
  cases coh with
  | word hn p s inventory lo hi =>
    obtain ⟨v, hv⟩ := q.coherentHamilton hn p s inventory lo hi
    exact hamiltonConnected hv x y
  | parallel cert conn =>
    obtain ⟨f, inj, long, edge, ab, dc⟩ := cert
    exact (q.parallelArcs f inj long edge ab dc x y).mpr
      (mapWalk (E := F.edge q.red) (R := fun u v => F.edge q.red u v ∨ (u = q.a ∧ v = q.c))
        (fun v => v) (fun {_ _} e => Walk.edge (Or.inl e)) (conn x y))
theorem finish_blue (q : Square F) (sep : ¬ Walk (F.edge q.blue) q.b q.d)
    (span : ∀ x, Walk (F.edge q.blue) q.b x ∨ Walk (F.edge q.blue) q.d x)
    (x y : Fin n) : Walk (q.flip.edge q.blue) x y := by
  let r : Square F := ⟨q.blue, q.red, q.different.symm, q.b, q.c, q.d, q.a, q.bc, q.cd, q.da, q.ab⟩
  have same (u v : Fin n) : q.flip.edge q.blue u v ↔ r.flip.edge r.red u v := by
    have border : r.border u v ↔ q.border u v := by simp only [Square.border, r] <;> grind
    by_cases hit : q.border u v
    · have on := r.onBorder (k := r.red) (border.mpr hit)
      change r.flip.edge r.red u v ↔ F.edge (if r.red = r.red then r.blue else if r.red = r.blue then r.red else r.red) u v at on
      rw [ite_eq_left rfl] at on
      exact (blueOn q hit).trans on.symm
    · exact (q.offBorder hit).trans (r.offBorder (fun e => hit (border.mp e))).symm
  let E (u v : Fin n) := F.edge q.blue u v ∨ (u = q.b ∧ v = q.d)
  have fromB (u : Fin n) : Walk E q.b u := by
    have lift {v z} (p : Walk (F.edge q.blue) v z) : Walk E v z :=
      mapWalk (E := F.edge q.blue) (R := E) (fun v => v) (fun {_ _} e => Walk.edge (Or.inl e)) p
    exact (span u).elim lift (fun p => .join (.edge (.inr ⟨rfl, rfl⟩)) (lift p))
  exact (walkCongr same x y).mpr ((r.joinsComponents sep x y).mpr (.join (.back (fromB x)) (fromB y)))
end Horizontal

section Assembly
open Vertical
variable {A : FinAbelianGroup} {S : SixRegCayley A} {a : Fin A.order}
variable {P O : Type} {w : P → Nat} {L : LayerChart A S a} {C : Columns L w O}
variable {F : Factors (CayleyAdj A S.gens)} {qs : List (Square F)}

theorem strip_return_iff {k : Fin 3} (B : StripList C k qs) (h : qs.Pairwise Apart)
    (hd : 2 ≤ L.d) (even : ∀ p, w p % 2 = 0) {I : Type} {next : I → I}
    (T : ReturnMap (Boundary (d := L.d) C.twist) next) (x y : Vertex P O w L.d) :
    Walk ((switchList F qs h).edge k) (C.point x) (C.point y) ↔
      Walk (fun i j => next i = j) (T.name (index x)) (T.name (index y)) :=
  (strip_walk_iff B h hd even x y).trans (T.walks _ _)

/-- The finish retains the strip arcs off its border and inserts the two horizontal edges. -/
def FinishDiagram (C : Columns L w O) (q : Square F) (u v : Vertex P O w L.d) : Prop :=
  (C.point u = q.a ∧ C.point v = q.b) ∨ (C.point u = q.d ∧ C.point v = q.c) ∨
    (Diagram C.twist u v ∧ ¬ q.border (C.point u) (C.point v))
theorem finish_walk_iff (q : Square F) (B : StripList C q.blue qs) (h : qs.Pairwise Apart)
    (free : Protected q.border qs) (x y : Vertex P O w L.d) :
    Walk ((reservedSquare q qs h free).flip.edge q.blue) (C.point x) (C.point y) ↔
      Walk (FinishDiagram C q) x y := by
  let r := reservedSquare q qs h free
  apply walkChart C.point C.pointBij
  intro u v
  by_cases b : q.border (C.point u) (C.point v)
  · have rev : q.border (C.point v) (C.point u) := Or.symm b
    have e : r.flip.edge q.blue (C.point u) (C.point v) ↔ rails q (C.point u) (C.point v) :=
      blueRails r b
    rw [e]
    unfold Sym FinishDiagram rails SameUndirEdge
    grind
  · have rev : ¬ q.border (C.point v) (C.point u) := fun t => b (Or.symm t)
    have nr : ¬ rails q (C.point u) (C.point v) := fun t => b (railFacts q t).1
    have e : r.flip.edge q.blue (C.point u) (C.point v) ↔ Sym (Diagram C.twist) u v :=
      (r.offBorder (k := q.blue) b).trans (strip_edge_iff B h u v)
    rw [e]
    unfold rails SameUndirEdge at nr
    unfold Sym FinishDiagram
    grind

theorem strip_and_finish_to_decomp (q : Square F) (B : StripList C q.blue qs)
    (h : qs.Pairwise Apart) (free : Protected q.border qs) (hd : 2 ≤ L.d)
    (even : ∀ p, w p % 2 = 0)
    (vertical : (∀ u v, Walk (FinishDiagram C q) u v) ∨
      ∃ lo hi : Vertex P O w L.d, C.point lo = q.b ∧ C.point hi = q.d ∧
        (¬ Walk (Boundary C.twist) (index lo) (index hi)) ∧
        ∀ u, Walk (Boundary C.twist) (index lo) u ∨ Walk (Boundary C.twist) (index hi) u)
    (coh : Finish (reservedSquare q qs h free))
    (third : ∀ k, k ≠ q.red → k ≠ q.blue →
      HorizontalPlan F k qs ∧ ∀ x y, Walk (Links F k qs) x y) : HasThreeHamiltonDecomp A S := by
  let r := reservedSquare q qs h free
  let G := switchList F qs h
  have blue (x y : Fin A.order) : Walk (r.flip.edge q.blue) x y := by
    rcases vertical with diagram | ⟨lo, hi, atB, atD, sep, span⟩
    · obtain ⟨u, rfl⟩ := C.pointBij.2 x
      obtain ⟨v, rfl⟩ := C.pointBij.2 y
      exact (finish_walk_iff q B h free u v).mpr (diagram u v)
    · have eqv := strip_walk_iff B h hd even
      refine finish_blue r ?_ ?_ x y
      · change ¬ Walk (G.edge q.blue) q.b q.d
        rw [← atB, ← atD]
        exact fun p => sep ((eqv lo hi).mp p)
      · intro z
        obtain ⟨v, rfl⟩ := C.pointBij.2 z
        rcases span (index v) with l | s
        · exact .inl (by change Walk (G.edge q.blue) q.b (C.point v); rw [← atB]; exact (eqv lo v).mpr l)
        · exact .inr (by change Walk (G.edge q.blue) q.d (C.point v); rw [← atD]; exact (eqv hi v).mpr s)
  apply r.flip.toDecomp A.order_pos
  intro k x y
  by_cases kr : k = q.red
  · subst k; exact finish_red r coh x y
  by_cases kb : k = q.blue
  · subst k; exact blue x y
  obtain ⟨plan, connected⟩ := third k kr kb
  exact (walkCongr (r.otherColour kr kb) x y).mpr ((horizontal_walk plan h x y).mpr (connected x y))
end Assembly
end AlspachSixReg.ZeroInv.StripBridge
