import AlspachSixReg.SpecGate
import AlspachSixReg.TwistedBundle
import AlspachSixReg.SmallOrderCerts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/- Partial Section 4 formalization. This source includes the pairwise-generation
   argument, the three-square lift, and the order-24 decomposition. The general
   index-two, three-sheet, index-three, circulant, doubled-triangle, and Sylow
   decomposition proofs remain incomplete. The four-sheet lemmas establish the
   starter residues and the choice of the interior cut. Lean was not run. -/

namespace AlspachSixReg

namespace SectionFour

abbrev Vertex (A : FinAbelianGroup) := Fin A.order

def multiple (A : FinAbelianGroup) (s : Vertex A) : Nat → Vertex A
  | 0 => A.zero
  | k + 1 => A.add (multiple A s k) s

def InDirection (A : FinAbelianGroup) (s x : Vertex A) : Prop :=
  ∃ p q : Nat, x = A.add (multiple A s p) (A.neg (multiple A s q))

def InSameCoset (A : FinAbelianGroup) (s x y : Vertex A) : Prop :=
  ∃ z, InDirection A s z ∧ A.add x z = y

def DirectionIndex (A : FinAbelianGroup) (s : Vertex A) (h : Nat) : Prop :=
  ∃ label : Vertex A → Fin h, (∀ i, ∃ x, label x = i) ∧
    ∀ x y, label x = label y ↔ InSameCoset A s x y

def Generator {A : FinAbelianGroup} (S : SixRegCayley A) (s : Vertex A) : Prop :=
  ∃ i, S.gens i = s

def InvFree {A : FinAbelianGroup} (S : SixRegCayley A) : Prop :=
  ∀ i, A.add (S.gens i) (S.gens i) ≠ A.zero

end SectionFour

open SectionFour

structure ClassicalInvFreeBaselines : Prop where
  smallQuarticFibre : SmallQuarticFibreHypothesis
  wlk09 : ∀ (A : FinAbelianGroup) (S : SixRegCayley A),
    InvFree S → A.order % 2 = 1 → HasThreeHamiltonDecomp A S
  dean06 : ∀ (A : FinAbelianGroup) (S : SixRegCayley A) (s : Vertex A),
    InvFree S → Generator S s → (∀ x, InDirection A s x) →
    HasThreeHamiltonDecomp A S
  westlund12 : ∀ (A : FinAbelianGroup) (S : SixRegCayley A) (s : Vertex A),
    InvFree S → Generator S s → DirectionIndex A s 2 →
    (∀ x, ComplementMember A S s x) → HasThreeHamiltonDecomp A S
  westlund14 : ∀ (A : FinAbelianGroup) (S : SixRegCayley A) (s : Vertex A) (h : Nat),
    InvFree S → A.order % 2 = 0 → Generator S s → DirectionIndex A s h → 4 ≤ h →
    (∀ u, Generator S u → u ≠ s → u ≠ A.neg s → ¬ InDirection A s (A.add u u)) →
    HasThreeHamiltonDecomp A S

namespace SectionFour

structure Triple (A : FinAbelianGroup) (S : SixRegCayley A) where
  dir : Fin 3 → Vertex A
  injective : Function.Injective dir
  opposite : ∀ i j, dir i ≠ A.neg (dir j)
  support : ∀ v, Generator S v ↔ ∃ i, v = dir i ∨ v = A.neg (dir i)

theorem Triple.nonzero {A : FinAbelianGroup} {S : SixRegCayley A}
    (P : Triple A S) (i : Fin 3) : P.dir i ≠ A.zero := by
  obtain ⟨r, hr⟩ := (P.support _).2 ⟨i, Or.inl rfl⟩
  exact fun h => S.gens_ne_zero r (hr.trans h)

theorem rectangle (A : FinAbelianGroup) (x s u : Vertex A) :
    A.add (A.add x s) u = A.add (A.add x u) s := by
  rw [A.add_assoc, A.add_comm s u, ← A.add_assoc]

theorem translateNe (A : FinAbelianGroup) (x s : Vertex A) (hs : s ≠ A.zero) :
    x ≠ A.add x s := by
  intro h
  exact hs (A.add_left_cancel ((A.add_zero x).trans h)).symm

theorem Triple.positiveEdgeUnique {A : FinAbelianGroup} {S : SixRegCayley A}
    (P : Triple A S) {i j : Fin 3} {x y : Vertex A}
    (h : SameUndirEdge x (A.add x (P.dir i)) y (A.add y (P.dir j))) :
    i = j ∧ x = y := by
  rcases h with ⟨rfl, he⟩ | ⟨hx, hy⟩
  · exact ⟨P.injective (A.add_left_cancel he), rfl⟩
  · rw [hx, A.add_assoc] at hy
    have hsum : A.add (P.dir j) (P.dir i) = A.zero :=
      A.add_left_cancel (hy.trans (A.add_zero y).symm)
    exact False.elim (P.opposite i j
      (A.add_left_cancel (hsum.trans (A.add_right_neg (P.dir j)).symm)))

structure Square (V : Type) where
  origin : V
  first : Fin 3
  second : Fin 3
  different : first ≠ second

namespace Square

theorem corners {A : FinAbelianGroup} {S : SixRegCayley A} (P : Triple A S)
    (Q : Square (Vertex A)) :
    [Q.origin, A.add Q.origin (P.dir Q.first),
      A.add (A.add Q.origin (P.dir Q.first)) (P.dir Q.second),
      A.add Q.origin (P.dir Q.second)].Nodup := by
  let x := Q.origin
  let s := P.dir Q.first
  let u := P.dir Q.second
  have hs : s ≠ A.zero := P.nonzero _
  have hu : u ≠ A.zero := P.nonzero _
  have hsu : A.add s u ≠ A.zero := by
    intro h
    exact P.opposite Q.second Q.first (A.add_left_cancel (h.trans (A.add_right_neg s).symm))
  have h01 := translateNe A x s hs
  have h02 : x ≠ A.add (A.add x s) u := by
    rw [A.add_assoc]
    exact translateNe A x _ hsu
  have h03 := translateNe A x u hu
  have h12 := translateNe A (A.add x s) u hu
  have h13 : A.add x s ≠ A.add x u :=
    fun h => Q.different (P.injective (A.add_left_cancel h))
  have h23 : A.add (A.add x s) u ≠ A.add x u := by
    rw [rectangle A x s u]
    exact Ne.symm (translateNe A (A.add x u) s hs)
  change [x, A.add x s, A.add (A.add x s) u, A.add x u].Nodup
  simp [List.nodup_cons, h01, h02, h03, h12, h13, h23]

def hits {V : Type} [DecidableEq V] (Q : Square V)
    (step : Fin 3 → V → V) (e : Fin 3 × V) : Bool :=
  (e.1 == Q.first && (e.2 == Q.origin || e.2 == step Q.second Q.origin)) ||
  (e.1 == Q.second && (e.2 == Q.origin || e.2 == step Q.first Q.origin))

def exchange {V : Type} (Q : Square V) (c : Fin 3) : Fin 3 :=
  if c = Q.first then Q.second else if c = Q.second then Q.first else c

def recolour {V : Type} [DecidableEq V] (Q : Square V) (step : Fin 3 → V → V)
    (owner : Fin 3 × V → Fin 3) (e : Fin 3 × V) : Fin 3 :=
  if Q.hits step e then Q.exchange (owner e) else owner e

theorem commute {V : Type} [DecidableEq V] (Q R : Square V) (step : Fin 3 → V → V)
    (disjoint : ∀ e, Q.hits step e = true → R.hits step e = false)
    (owner : Fin 3 × V → Fin 3) :
    Q.recolour step (R.recolour step owner) = R.recolour step (Q.recolour step owner) := by
  funext e
  cases h : Q.hits step e with
  | false => simp [recolour, h]
  | true => simp [recolour, h, disjoint e h]

def paint {V : Type} [DecidableEq V] (step : Fin 3 → V → V)
    (qs : List (Square V)) : Fin 3 × V → Fin 3 :=
  qs.foldl (fun owner q => q.recolour step owner) Prod.fst

theorem degreeBalance (A : FinAbelianGroup) (x s u : Vertex A) (weight : Vertex A → Nat) :
    (weight x + weight (A.add x s)) +
      (weight (A.add x u) + weight (A.add (A.add x u) s)) =
    (weight x + weight (A.add x u)) +
      (weight (A.add x s) + weight (A.add (A.add x s) u)) := by
  rw [rectangle A x u s]
  omega

end Square

/-- A nonempty directed vertex list. Its closing edge is counted separately. -/
inductive Word (V : Type) where
  | point (x : V)
  | cons (x : V) (tail : Word V)

namespace Word

variable {V : Type}

def first : Word V → V
  | .point x => x
  | .cons x _ => x

def last : Word V → V
  | .point x => x
  | .cons _ p => p.last

def follow : Word V → Word V → Word V
  | .point x, q => .cons x q
  | .cons x p, q => .cons x (p.follow q)

def reverse : Word V → Word V
  | .point x => .point x
  | .cons x p => p.reverse.follow (.point x)

def mass : Word V → (V → Nat) → Nat
  | .point x, f => f x
  | .cons x p, f => f x + p.mass f

def inside : Word V → (V → V → Nat) → Nat
  | .point _, _ => 0
  | .cons x p, w => w x p.first + p.inside w

def closed (p : Word V) (w : V → V → Nat) : Nat :=
  p.inside w + w p.last p.first

@[simp] theorem firstFollow (p q : Word V) : (p.follow q).first = p.first := by
  cases p <;> rfl

@[simp] theorem lastFollow (p q : Word V) : (p.follow q).last = q.last := by
  induction p with
  | point x => rfl
  | cons x p ih => exact ih

@[simp] theorem massFollow (p q : Word V) (f : V → Nat) :
    (p.follow q).mass f = p.mass f + q.mass f := by
  induction p with
  | point x => rfl
  | cons x p ih => simp [follow, mass, ih, Nat.add_assoc]

@[simp] theorem insideFollow (p q : Word V) (w : V → V → Nat) :
    (p.follow q).inside w = p.inside w + w p.last q.first + q.inside w := by
  induction p with
  | point x => simp [follow, inside, last]
  | cons x p ih => simp [follow, inside, last, ih, Nat.add_assoc]

@[simp] theorem firstReverse (p : Word V) : p.reverse.first = p.last := by
  induction p with
  | point x => rfl
  | cons x p ih => simpa [reverse, last] using ih

@[simp] theorem lastReverse (p : Word V) : p.reverse.last = p.first := by
  cases p <;> simp [reverse, first, last]

@[simp] theorem massReverse (p : Word V) (f : V → Nat) : p.reverse.mass f = p.mass f := by
  induction p with
  | point x => rfl
  | cons x p ih => simp [reverse, mass, ih, Nat.add_comm]

theorem reverseWeight (p : Word V) (w : V → V → Nat) :
    p.reverse.inside w = p.inside (fun x y => w y x) := by
  induction p with
  | point x => rfl
  | cons x p ih => simp [reverse, inside, first, ih, Nat.add_comm]

theorem reverseClosed (p : Word V) (w : V → V → Nat) :
    p.reverse.closed w = p.closed (fun x y => w y x) := by
  simp [closed, reverseWeight]

theorem reverseClosedSymm (p : Word V) (w : V → V → Nat)
    (hw : ∀ i j, w i j = w j i) : p.reverse.closed w = p.closed w := by
  rw [p.reverseClosed, show (fun i j => w j i) = w from funext (fun i => funext (fun j => hw j i))]

def SameTour (p q : Word V) : Prop :=
  (∀ f, p.mass f = q.mass f) ∧ ∀ w, p.closed w = q.closed w

theorem rotate (p q : Word V) : (p.follow q).SameTour (q.follow p) := by
  constructor
  · intro f
    simp [Nat.add_comm]
  · intro w
    simp [closed, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

def arrow [DecidableEq V] (u v x y : V) : Nat :=
  if x = u ∧ y = v then 1 else 0

theorem splitInside [DecidableEq V] (p : Word V) (u v : V)
    (hp : 0 < p.inside (arrow u v)) :
    ∃ l r : Word V, p = l.follow r ∧ l.last = u ∧ r.first = v := by
  induction p with
  | point x => simp [inside] at hp
  | cons x p ih =>
    by_cases h : x = u ∧ p.first = v
    · exact ⟨.point x, p, rfl, h.1, h.2⟩
    · have hzero : arrow u v x p.first = 0 := ite_eq_right h
      have hinner : 0 < p.inside (arrow u v) := by
        simpa only [inside, hzero, Nat.zero_add] using hp
      obtain ⟨l, r, he, hl, hr⟩ := ih hinner
      exact ⟨.cons x l, r, congrArg (Word.cons x) he, hl, hr⟩

theorem openAt [DecidableEq V] (p : Word V) (u v : V)
    (hp : 0 < p.closed (arrow u v)) :
    ∃ q : Word V, p.SameTour q ∧ q.last = u ∧ q.first = v := by
  by_cases h : p.last = u ∧ p.first = v
  · exact ⟨p, ⟨fun _ => rfl, fun _ => rfl⟩, h⟩
  · have hz : arrow u v p.last p.first = 0 := ite_eq_right h
    have hi : 0 < p.inside (arrow u v) := by simpa only [closed, hz, Nat.add_zero] using hp
    obtain ⟨l, r, rfl, hl, hr⟩ := splitInside p u v hi
    exact ⟨r.follow l, rotate l r, (lastFollow r l).trans hl, (firstFollow r l).trans hr⟩

theorem splitAtTwo [DecidableEq V] (p : Word V) (x y u v : V)
    (distinct : ¬ (x = u ∧ y = v))
    (hxy : 0 < p.closed (arrow x y)) (huv : 0 < p.closed (arrow u v)) :
    ∃ l r : Word V, p.SameTour (l.follow r) ∧
      l.first = y ∧ r.last = x ∧ l.last = u ∧ r.first = v := by
  obtain ⟨q, hq, hx, hy⟩ := openAt p x y hxy
  have hz : arrow u v q.last q.first = 0 := by
    rw [hx, hy]
    exact ite_eq_right distinct
  rw [hq.2, closed, hz, Nat.add_zero] at huv
  obtain ⟨l, r, he, hl, hr⟩ := splitInside q u v huv
  rw [he, lastFollow] at hx
  rw [he, firstFollow] at hy
  exact ⟨l, r, he ▸ hq, hy, hx, hl, hr⟩

/-- The two corresponding intervals between successive cuts form one closed word. -/
def interval (p q : Word V) : Word V := p.follow q.reverse

theorem intervalMass (p q : Word V) (f : V → Nat) :
    (interval p q).mass f = p.mass f + q.mass f := by simp [interval]

theorem intervalEdges (p q : Word V) (w : V → V → Nat) (hw : ∀ x y, w x y = w y x) :
    (interval p q).closed w =
      p.inside w + q.inside w + w p.last q.last + w q.first p.first := by
  have flip : (fun x y => w y x) = w := funext (fun x => funext (fun y => hw y x))
  simp [interval, closed, reverseWeight, flip, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem coherentSwitch [DecidableEq V] (p : Word V) (x y u v : V)
    (distinct : ¬ (x = u ∧ y = v))
    (hxy : 0 < p.closed (arrow x y)) (huv : 0 < p.closed (arrow u v)) :
    ∃ q : Word V, (∀ f, q.mass f = p.mass f) ∧
      ∀ w : V → V → Nat, (∀ i j, w i j = w j i) →
        q.closed w + w x y + w u v = p.closed w + w x u + w y v := by
  obtain ⟨l, r, he, hy, hx, hu, hv⟩ := splitAtTwo p x y u v distinct hxy huv
  refine ⟨interval l r, ?_, ?_⟩
  · intro f
    rw [intervalMass, he.1, massFollow]
  · intro w hw
    rw [intervalEdges l r w hw, he.2 w]
    simp only [closed, insideFollow, lastFollow, firstFollow, hy, hx, hu, hv]
    rw [hw u x, hw v y]
    omega

end Word

/-- The two cuts at a branch come from different child trees. Orienting adjacent
    direction cycles oppositely turns the directed cross connections into
    positive-tail and positive-head connections. -/
inductive JoinTree (V : Type) where
  | leaf (cycle : Word V)
  | link (left right : JoinTree V) (x y u v : V)

namespace JoinTree

variable {V : Type}

def vertices : JoinTree V → (V → Nat) → Nat
  | .leaf p, f => p.mass f
  | .link l r _ _ _ _, f => l.vertices f + r.vertices f

def original : JoinTree V → (V → V → Nat) → Nat
  | .leaf p, w => p.closed w
  | .link l r _ _ _ _, w => l.original w + r.original w

def removed : JoinTree V → (V → V → Nat) → Nat
  | .leaf _, _ => 0
  | .link l r x y u v, w => l.removed w + r.removed w + w x y + w u v

def inserted : JoinTree V → (V → V → Nat) → Nat
  | .leaf _, _ => 0
  | .link l r x y u v, w => l.inserted w + r.inserted w + w x v + w u y

def Legal [DecidableEq V] : JoinTree V → Prop
  | .leaf _ => True
  | .link l r x y u v =>
    l.Legal ∧ r.Legal ∧ l.removed (Word.arrow x y) < l.original (Word.arrow x y) ∧
      r.removed (Word.arrow u v) < r.original (Word.arrow u v)

theorem realize [DecidableEq V] (t : JoinTree V) (ht : t.Legal) :
    ∃ p : Word V, (∀ f, p.mass f = t.vertices f) ∧
      ∀ w, p.closed w + t.removed w = t.original w + t.inserted w := by
  induction t with
  | leaf p => exact ⟨p, fun _ => rfl, fun _ => rfl⟩
  | link l r x y u v il ir =>
    obtain ⟨hl, hr, hx, hu⟩ := ht
    obtain ⟨a, av, ae⟩ := il hl
    obtain ⟨b, bv, be⟩ := ir hr
    have ha : 0 < a.closed (Word.arrow x y) := by
      have h := ae (Word.arrow x y)
      omega
    have hb : 0 < b.closed (Word.arrow u v) := by
      have h := be (Word.arrow u v)
      omega
    obtain ⟨p, ap, px, py⟩ := a.openAt x y ha
    obtain ⟨q, bq, qu, qv⟩ := b.openAt u v hb
    refine ⟨p.follow q, ?_, ?_⟩
    · intro f
      simp only [Word.massFollow, vertices, ← ap.1 f, ← bq.1 f, av f, bv f]
    · intro w
      have hp := ae w
      have hq := be w
      rw [ap.2 w, Word.closed, px, py] at hp
      rw [bq.2 w, Word.closed, qu, qv] at hq
      simp only [Word.closed, Word.insideFollow, Word.firstFollow, Word.lastFollow,
        px, py, qu, qv, original, inserted, removed]
      omega

end JoinTree

def ModelAdj {n : Nat} (step : Fin 3 → Fin n → Fin n) (u v : Fin n) : Prop :=
  ∃ d, step d u = v ∨ step d v = u

instance {n : Nat} (step : Fin 3 → Fin n → Fin n) (u v : Fin n) :
    Decidable (ModelAdj step u v) :=
  inferInstanceAs (Decidable (∃ d : Fin 3, step d u = v ∨ step d v = u))

local instance {n : Nat} (u v x y : Fin n) : Decidable (SameUndirEdge u v x y) :=
  inferInstanceAs (Decidable ((u = x ∧ v = y) ∨ (u = y ∧ v = x)))

theorem edgeTrans {n : Nat} {a b c d e f : Fin n}
    (h : SameUndirEdge a b c d) (k : SameUndirEdge c d e f) :
    SameUndirEdge a b e f := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact k
  · exact SameUndirEdge.symm_pair k

def RoutesOK {n : Nat} (hn : 0 < n) (step : Fin 3 → Fin n → Fin n)
    (owner : Fin 3 × Fin n → Fin 3) (tour : Fin 3 → Fin n → Fin n) : Prop :=
  (∀ c i j, tour c i = tour c j → i = j) ∧
  (∀ c x, ∃ i, tour c i = x) ∧
  (∀ c i, ∃ d,
    (owner (d, tour c i) = c ∧ step d (tour c i) = tour c (cycNext hn i)) ∨
    (owner (d, tour c (cycNext hn i)) = c ∧ step d (tour c (cycNext hn i)) = tour c i)) ∧
  (∀ d x, ∃ i,
    SameUndirEdge x (step d x)
      (tour (owner (d, x)) i) (tour (owner (d, x)) (cycNext hn i))) ∧
  (∀ d e x y, SameUndirEdge x (step d x) y (step e y) → d = e ∧ x = y)

theorem routesGiveDecomposition {n : Nat} (hn : 3 ≤ n)
    (step : Fin 3 → Fin n → Fin n) (owner : Fin 3 × Fin n → Fin 3)
    (tour : Fin 3 → Fin n → Fin n) (h : RoutesOK (by omega) step owner tour) :
    HasSimpleThreeDecomp n (ModelAdj step) := by
  obtain ⟨hinj, hsur, hwalk, hcover, hsimple⟩ := h
  have hedge (c : Fin 3) (i : Fin n) :
      ∃ d x, owner (d, x) = c ∧
        SameUndirEdge (tour c i) (tour c (cycNext (by omega) i)) x (step d x) := by
    obtain ⟨d, ⟨ho, he⟩ | ⟨ho, he⟩⟩ := hwalk c i
    · exact ⟨d, _, ho, Or.inl ⟨rfl, he.symm⟩⟩
    · exact ⟨d, _, ho, Or.inr ⟨he.symm, rfl⟩⟩
  refine ⟨{ n_ge_three := hn, cyc := tour, is_ham := ?_,
            edge_disjoint := ?_, edge_cover := ?_ }⟩
  · intro c
    refine ⟨hn, ⟨hinj c, hsur c⟩, ?_⟩
    intro i
    obtain ⟨d, ⟨_, he⟩ | ⟨_, he⟩⟩ := hwalk c i
    · exact ⟨d, Or.inl he⟩
    · exact ⟨d, Or.inr he⟩
  · intro c k hck i j he
    obtain ⟨d, x, hx, hdx⟩ := hedge c i
    obtain ⟨e, y, hy, hey⟩ := hedge k j
    obtain ⟨rfl, rfl⟩ :=
      hsimple d e x y (edgeTrans (SameUndirEdge.comm hdx) (edgeTrans he hey))
    exact hck (hx.symm.trans hy)
  · intro u v huv
    obtain ⟨d, he | he⟩ := huv
    · obtain ⟨i, hi⟩ := hcover d u
      exact ⟨owner (d, u), i, he ▸ hi⟩
    · obtain ⟨i, hi⟩ := hcover d v
      exact ⟨owner (d, v), i, SameUndirEdge.symm_pair (he ▸ hi)⟩

private def readTour {n : Nat} (hn : 0 < n) (a b c : List Nat)
    (colour : Fin 3) (i : Fin n) : Fin n :=
  let row := if colour = 0 then a else if colour = 1 then b else c
  ⟨getNat row i.val % n, Nat.mod_lt _ hn⟩

/-- Encode a coordinate pair by three times the first coordinate plus the second. -/
def planeStep (d : Fin 3) (x : Fin 9) : Fin 9 :=
  let p := (x.val / 3 + (if d = 1 then 0 else 1)) % 3
  let q := (x.val % 3 + (if d = 0 then 0 else 1)) % 3
  ⟨3 * p + q, by
    have hp : p < 3 := Nat.mod_lt _ (by decide)
    have hq : q < 3 := Nat.mod_lt _ (by decide)
    omega⟩

def planeSquare (i : Fin 3) : Square (Fin 9) :=
  if i = 0 then ⟨0, 0, 1, by decide⟩
  else if i = 1 then ⟨2, 0, 2, by decide⟩
  else ⟨7, 1, 2, by decide⟩

theorem planeEdgesDisjoint :
    ∀ (i j d : Fin 3) (x : Fin 9), i ≠ j →
      (planeSquare i).hits planeStep (d, x) = true →
      (planeSquare j).hits planeStep (d, x) = false := by decide

def planeLabel (d : Fin 3) (x : Fin 9) : Nat :=
  if d = 0 then x.val % 3 else if d = 1 then x.val / 3
  else (x.val / 3 + 3 - x.val % 3) % 3

def planeLinks (d : Fin 3) : List (Nat × Nat) :=
  [planeSquare 0, planeSquare 1, planeSquare 2].filterMap fun q =>
    if d = q.first then some (planeLabel d q.origin, planeLabel d (planeStep q.second q.origin))
    else if d = q.second then some (planeLabel d q.origin, planeLabel d (planeStep q.first q.origin))
    else none

theorem planeCosetLinks :
    planeLinks 0 = [(0, 1), (2, 0)] ∧
    planeLinks 1 = [(0, 1), (2, 0)] ∧
    planeLinks 2 = [(1, 2), (1, 0)] := by decide

private def planeTour : Fin 3 → Fin 9 → Fin 9 :=
  readTour (by decide)
    [0,6,5,8,2,3,4,7,1] [0,3,5,4,1,2,7,6,8] [0,2,5,1,6,3,7,8,4]

theorem planeDecomposition : HasSimpleThreeDecomp 9 (ModelAdj planeStep) := by
  apply routesGiveDecomposition (by decide) planeStep
    (Square.paint planeStep [planeSquare 0, planeSquare 1, planeSquare 2]) planeTour
  unfold RoutesOK
  decide

def jump24 (a b c : Fin 24) (d : Fin 3) (x : Fin 24) : Fin 24 :=
  let s := if d = 0 then a else if d = 1 then b else c
  ⟨(x.val + s.val) % 24, Nat.mod_lt _ (by decide)⟩

def squares24 : List (Square (Fin 24)) :=
  [⟨0, 0, 1, by decide⟩, ⟨1, 0, 1, by decide⟩,
   ⟨6, 1, 2, by decide⟩, ⟨7, 1, 2, by decide⟩,
   ⟨3, 0, 2, by decide⟩, ⟨13, 0, 2, by decide⟩, ⟨8, 0, 2, by decide⟩]

private def tour24 : Fin 3 → Fin 24 → Fin 24 :=
  readTour (by decide)
    [0,15,6,21,12,18,3,9,13,19,10,14,8,23,17,2,11,20,5,1,16,7,22,4]
    [0,9,5,14,18,22,2,6,12,8,4,13,7,3,23,19,15,11,17,21,1,10,16,20]
    [0,6,10,4,19,1,7,11,5,23,14,20,2,8,17,13,22,16,12,3,21,15,9,18]

private def nbr24T : BTree Nat := (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 17) (.lf 0))) (.nd (.nd (.lf 13) (.lf 5)) (.nd (.lf 21) (.lf 0)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 19) (.lf 0))) (.nd (.nd (.lf 15) (.lf 7)) (.nd (.lf 23) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 18) (.lf 0))) (.nd (.nd (.lf 14) (.lf 6)) (.nd (.lf 22) (.lf 0)))) (.nd (.nd (.nd (.lf 12) (.lf 4)) (.nd (.lf 20) (.lf 0))) (.nd (.nd (.lf 16) (.lf 8)) (.lf 0))))) (.nd (.nd (.nd (.nd (.nd (.lf 6) (.lf 22)) (.nd (.lf 14) (.lf 0))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 18) (.lf 0)))) (.nd (.nd (.nd (.lf 8) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 12) (.lf 4)) (.nd (.lf 20) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 7) (.lf 23)) (.nd (.lf 15) (.lf 0))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 19) (.lf 0)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 17) (.lf 0))) (.nd (.nd (.lf 13) (.lf 5)) (.nd (.lf 21) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 4) (.lf 20)) (.nd (.lf 12) (.lf 0))) (.nd (.nd (.lf 8) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 6) (.lf 22)) (.nd (.lf 14) (.lf 0))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 18) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 5) (.lf 21)) (.nd (.lf 13) (.lf 0))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 17) (.lf 0)))) (.nd (.nd (.nd (.lf 7) (.lf 23)) (.nd (.lf 15) (.lf 0))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 19) (.lf 0)))))) (.lf 0))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 15) (.lf 7)) (.nd (.lf 23) (.lf 0))) (.nd (.nd (.lf 19) (.lf 11)) (.nd (.lf 3) (.lf 0)))) (.nd (.nd (.nd (.lf 17) (.lf 9)) (.nd (.lf 1) (.lf 0))) (.nd (.nd (.lf 21) (.lf 13)) (.nd (.lf 5) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 8)) (.lf 0)) (.nd (.nd (.lf 20) (.lf 12)) (.nd (.lf 4) (.lf 0)))) (.nd (.nd (.nd (.lf 18) (.lf 10)) (.nd (.lf 2) (.lf 0))) (.nd (.nd (.lf 22) (.lf 14)) (.nd (.lf 6) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 18) (.lf 10)) (.nd (.lf 2) (.lf 0))) (.nd (.nd (.lf 22) (.lf 14)) (.nd (.lf 6) (.lf 0)))) (.nd (.nd (.nd (.lf 20) (.lf 12)) (.nd (.lf 4) (.lf 0))) (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 8) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 19) (.lf 11)) (.nd (.lf 3) (.lf 0))) (.nd (.nd (.lf 23) (.lf 15)) (.nd (.lf 7) (.lf 0)))) (.nd (.nd (.nd (.lf 21) (.lf 13)) (.nd (.lf 5) (.lf 0))) (.nd (.nd (.lf 1) (.lf 17)) (.nd (.lf 9) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 20) (.lf 12)) (.nd (.lf 4) (.lf 0))) (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 22) (.lf 14)) (.nd (.lf 6) (.lf 0))) (.nd (.nd (.lf 2) (.lf 18)) (.nd (.lf 10) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 21) (.lf 13)) (.nd (.lf 5) (.lf 0))) (.nd (.nd (.lf 1) (.lf 17)) (.nd (.lf 9) (.lf 0)))) (.nd (.nd (.nd (.lf 23) (.lf 15)) (.nd (.lf 7) (.lf 0))) (.nd (.nd (.lf 3) (.lf 19)) (.nd (.lf 11) (.lf 0)))))) (.lf 0))))

private def cert24T : TreeSexticCert :=
  { v0 := (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 11)) (.nd (.lf 13) (.lf 0))) (.nd (.nd (.lf 12) (.lf 16)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 6) (.lf 5)) (.nd (.lf 10) (.lf 0))) (.nd (.nd (.lf 3) (.lf 22)) (.nd (.lf 17) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 15) (.lf 20)) (.nd (.lf 19) (.lf 0))) (.nd (.nd (.lf 18) (.lf 7)) (.nd (.lf 23) (.lf 0)))) (.nd (.nd (.nd (.lf 21) (.lf 1)) (.nd (.lf 14) (.lf 0))) (.nd (.nd (.lf 9) (.lf 4)) (.nd (.lf 2) (.lf 0)))))), v0Inv := (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 20)) (.nd (.lf 12) (.lf 0))) (.nd (.nd (.lf 23) (.lf 17)) (.nd (.lf 4) (.lf 0)))) (.nd (.nd (.nd (.lf 15) (.lf 5)) (.nd (.lf 10) (.lf 0))) (.nd (.nd (.lf 2) (.lf 22)) (.nd (.lf 11) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 19) (.lf 14)) (.nd (.lf 7) (.lf 0))) (.nd (.nd (.lf 18) (.lf 3)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 6) (.lf 9)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 21) (.lf 13)) (.nd (.lf 1) (.lf 0)))))), s0 := (.nd (.nd (.nd (.nd (.nd (.lf 15) (.lf 7)) (.nd (.lf 23) (.lf 0))) (.nd (.nd (.lf 0) (.lf 5)) (.nd (.lf 18) (.lf 0)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 14) (.lf 0))) (.nd (.nd (.lf 21) (.lf 4)) (.nd (.lf 8) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 2)) (.nd (.lf 13) (.lf 0))) (.nd (.nd (.lf 1) (.lf 12)) (.nd (.lf 19) (.lf 0)))) (.nd (.nd (.nd (.lf 9) (.lf 10)) (.nd (.lf 20) (.lf 0))) (.nd (.nd (.lf 22) (.lf 17)) (.nd (.lf 6) (.lf 0)))))),
     v1 := (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 15)) (.nd (.lf 12) (.lf 0))) (.nd (.nd (.lf 18) (.lf 1)) (.nd (.lf 7) (.lf 0)))) (.nd (.nd (.nd (.lf 5) (.lf 17)) (.nd (.lf 4) (.lf 0))) (.nd (.nd (.lf 2) (.lf 16)) (.nd (.lf 23) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 9) (.lf 11)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 22) (.lf 10)) (.nd (.lf 3) (.lf 0)))) (.nd (.nd (.nd (.lf 14) (.lf 21)) (.nd (.lf 13) (.lf 0))) (.nd (.nd (.lf 6) (.lf 20)) (.nd (.lf 19) (.lf 0)))))), v1Inv := (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 22)) (.nd (.lf 9) (.lf 0))) (.nd (.nd (.lf 10) (.lf 23)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 6) (.lf 4)) (.nd (.lf 21) (.lf 0))) (.nd (.nd (.lf 7) (.lf 5)) (.nd (.lf 3) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 20) (.lf 18)) (.nd (.lf 1) (.lf 0))) (.nd (.nd (.lf 2) (.lf 19)) (.nd (.lf 11) (.lf 0)))) (.nd (.nd (.nd (.lf 13) (.lf 15)) (.nd (.lf 17) (.lf 0))) (.nd (.nd (.lf 12) (.lf 14)) (.nd (.lf 16) (.lf 0)))))), s1 := (.nd (.nd (.nd (.nd (.nd (.lf 9) (.lf 20)) (.nd (.lf 4) (.lf 0))) (.nd (.nd (.lf 13) (.lf 0)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 6) (.lf 22)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 12) (.lf 2)) (.nd (.lf 18) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 10) (.lf 21)) (.nd (.lf 5) (.lf 0))) (.nd (.nd (.lf 14) (.lf 1)) (.nd (.lf 7) (.lf 0)))) (.nd (.nd (.nd (.lf 23) (.lf 15)) (.nd (.lf 17) (.lf 0))) (.nd (.nd (.lf 3) (.lf 19)) (.nd (.lf 11) (.lf 0)))))),
     v2 := (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 22)) (.nd (.lf 5) (.lf 0))) (.nd (.nd (.lf 19) (.lf 21)) (.nd (.lf 2) (.lf 0)))) (.nd (.nd (.nd (.lf 10) (.lf 12)) (.nd (.lf 14) (.lf 0))) (.nd (.nd (.lf 7) (.lf 9)) (.nd (.lf 17) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 6) (.lf 16)) (.nd (.lf 23) (.lf 0))) (.nd (.nd (.lf 1) (.lf 15)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 4) (.lf 3)) (.nd (.lf 20) (.lf 0))) (.nd (.nd (.lf 11) (.lf 18)) (.nd (.lf 13) (.lf 0)))))), v2Inv := (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 17)) (.nd (.lf 13) (.lf 0))) (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 18) (.lf 0)))) (.nd (.nd (.nd (.lf 12) (.lf 23)) (.nd (.lf 2) (.lf 0))) (.nd (.nd (.lf 1) (.lf 16)) (.nd (.lf 10) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 5) (.lf 14)) (.nd (.lf 22) (.lf 0))) (.nd (.nd (.lf 8) (.lf 20)) (.nd (.lf 15) (.lf 0)))) (.nd (.nd (.nd (.lf 19) (.lf 4)) (.nd (.lf 7) (.lf 0))) (.nd (.nd (.lf 6) (.lf 9)) (.nd (.lf 21) (.lf 0)))))), s2 := (.nd (.nd (.nd (.nd (.nd (.lf 6) (.lf 12)) (.nd (.lf 17) (.lf 0))) (.nd (.nd (.lf 19) (.lf 2)) (.nd (.lf 3) (.lf 0)))) (.nd (.nd (.nd (.lf 8) (.lf 0)) (.nd (.lf 4) (.lf 0))) (.nd (.nd (.lf 10) (.lf 16)) (.nd (.lf 20) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 7) (.lf 13)) (.nd (.lf 18) (.lf 0))) (.nd (.nd (.lf 23) (.lf 15)) (.nd (.lf 22) (.lf 0)))) (.nd (.nd (.nd (.lf 21) (.lf 1)) (.nd (.lf 5) (.lf 0))) (.nd (.nd (.lf 11) (.lf 14)) (.nd (.lf 9) (.lf 0)))))) }

private theorem jump24_iff (a b c x y : Fin 24) :
    ModelAdj (jump24 a b c) x y ↔
      (x.val + a.val) % 24 = y.val ∨ (y.val + a.val) % 24 = x.val ∨
      (x.val + b.val) % 24 = y.val ∨ (y.val + b.val) % 24 = x.val ∨
      (x.val + c.val) % 24 = y.val ∨ (y.val + c.val) % 24 = x.val := by
  constructor
  · rintro ⟨d, h | h⟩
    · have h3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
      rcases h3 d with rfl | rfl | rfl
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg Fin.val h)))))
    · have h3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
      rcases h3 d with rfl | rfl | rfl
      · exact Or.inr (Or.inl (congrArg Fin.val h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Fin.val h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg Fin.val h)))))
  · rintro (h | h | h | h | h | h)
    · exact ⟨0, Or.inl (Fin.ext h)⟩
    · exact ⟨0, Or.inr (Fin.ext h)⟩
    · exact ⟨1, Or.inl (Fin.ext h)⟩
    · exact ⟨1, Or.inr (Fin.ext h)⟩
    · exact ⟨2, Or.inl (Fin.ext h)⟩
    · exact ⟨2, Or.inr (Fin.ext h)⟩

theorem normalizedOrder24 : HasSimpleThreeDecomp 24 (ModelAdj (jump24 9 4 6)) := by
  have h0 : HasSimpleThreeDecomp 24 (sexticAdjT 24 nbr24T) :=
    checkTreeSextic_sound nbr24T cert24T rfl
  refine HasSimpleThreeDecomp.transport (fun x => x) ⟨fun _ _ e => e, fun x => ⟨x, rfl⟩⟩ ?_ h0
  intro x y
  have hEq : allLt 24 (fun u =>
      Nat.beq (nbr24T.get (8 * u)) ((u + 9) % 24) &&
      Nat.beq (nbr24T.get (8 * u + 1)) ((u + 15) % 24) &&
      Nat.beq (nbr24T.get (8 * u + 2)) ((u + 4) % 24) &&
      Nat.beq (nbr24T.get (8 * u + 3)) ((u + 20) % 24) &&
      Nat.beq (nbr24T.get (8 * u + 4)) ((u + 6) % 24) &&
      Nat.beq (nbr24T.get (8 * u + 5)) ((u + 18) % 24)) = true := rfl
  have hx := (allLt_iff 24 _).mp hEq x.val x.isLt
  simp only [Bool.and_eq_true, Nat.beq_eq] at hx
  rcases hx with ⟨⟨⟨⟨⟨h0', h1'⟩, h2'⟩, h3'⟩, h4'⟩, h5'⟩
  rw [sexticAdjT, h0', h1', h2', h3', h4', h5', jump24_iff]
  have hxlt := x.isLt; have hylt := y.isLt
  constructor <;> intro h <;> rcases h with h | h | h | h | h | h <;>
    first
    | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega))
    | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

private def five24 (x : Fin 24) : Fin 24 :=
  ⟨(5 * x.val) % 24, Nat.mod_lt _ (by decide)⟩

private def jump24Bool (a b c x y : Nat) : Bool :=
  Nat.beq ((x + a) % 24) y || Nat.beq ((y + a) % 24) x ||
  Nat.beq ((x + b) % 24) y || Nat.beq ((y + b) % 24) x ||
  Nat.beq ((x + c) % 24) y || Nat.beq ((y + c) % 24) x

private theorem jump24Bool_iff (a b c x y : Fin 24) :
    jump24Bool a.val b.val c.val x.val y.val = true ↔ ModelAdj (jump24 a b c) x y := by
  rw [jump24_iff]
  simp only [jump24Bool, Bool.or_eq_true, Nat.beq_eq, or_assoc]

private theorem jump24_eq_of_bool (a1 b1 c1 a2 b2 c2 : Fin 24)
    (h : allLt 24 (fun x => allLt 24 (fun y =>
      Bool.beq (jump24Bool a1.val b1.val c1.val x y)
               (jump24Bool a2.val b2.val c2.val x y))) = true) :
    ∀ x y : Fin 24, ModelAdj (jump24 a1 b1 c1) x y ↔ ModelAdj (jump24 a2 b2 c2) x y := by
  intro x y
  rw [← jump24Bool_iff, ← jump24Bool_iff]
  have hb := (allLt_iff 24 _).mp ((allLt_iff 24 _).mp h x.val x.isLt) y.val y.isLt
  have heq : jump24Bool a1.val b1.val c1.val x.val y.val =
      jump24Bool a2.val b2.val c2.val x.val y.val := eq_of_beq hb
  rw [heq]

private theorem jump24_five_of_bool (a1 b1 c1 a2 b2 c2 : Fin 24)
    (h : allLt 24 (fun x => allLt 24 (fun y =>
      Bool.beq (jump24Bool a1.val b1.val c1.val x y)
               (jump24Bool a2.val b2.val c2.val ((5 * x) % 24) ((5 * y) % 24)))) = true) :
    ∀ x y : Fin 24, ModelAdj (jump24 a1 b1 c1) x y ↔ ModelAdj (jump24 a2 b2 c2) (five24 x) (five24 y) := by
  intro x y
  rw [← jump24Bool_iff, ← jump24Bool_iff]
  have hb := (allLt_iff 24 _).mp ((allLt_iff 24 _).mp h x.val x.isLt) y.val y.isLt
  have heq : jump24Bool a1.val b1.val c1.val x.val y.val =
      jump24Bool a2.val b2.val c2.val ((5 * x.val) % 24) ((5 * y.val) % 24) := eq_of_beq hb
  change jump24Bool a1.val b1.val c1.val x.val y.val = true ↔
    jump24Bool a2.val b2.val c2.val ((5 * x.val) % 24) ((5 * y.val) % 24) = true
  rw [heq]

theorem gcdThreeOrder24 (a b c : Fin 24)
    (ha : Nat.gcd 24 a.val = 3) (hb : Nat.gcd 24 b.val = 4) (hc : Nat.gcd 24 c.val = 6) :
    HasSimpleThreeDecomp 24 (ModelAdj (jump24 a b c)) := by
  have hi_cases : ∀ i : Fin 24, Nat.gcd 24 i.val = 3 → i = 3 ∨ i = 9 ∨ i = 15 ∨ i = 21 := by decide
  have hj_cases : ∀ j : Fin 24, Nat.gcd 24 j.val = 4 → j = 4 ∨ j = 20 := by decide
  have hk_cases : ∀ k : Fin 24, Nat.gcd 24 k.val = 6 → k = 6 ∨ k = 18 := by decide
  have hnorm : (∀ x y, ModelAdj (jump24 9 4 6) x y ↔ ModelAdj (jump24 a b c) x y) ∨
      (∀ x y, ModelAdj (jump24 9 4 6) x y ↔ ModelAdj (jump24 a b c) (five24 x) (five24 y)) := by
    rcases hi_cases a ha with rfl | rfl | rfl | rfl <;>
    rcases hj_cases b hb with rfl | rfl <;>
    rcases hk_cases c hc with rfl | rfl
    · exact Or.inr (jump24_five_of_bool 9 4 6 3 4 6 rfl)
    · exact Or.inr (jump24_five_of_bool 9 4 6 3 4 18 rfl)
    · exact Or.inr (jump24_five_of_bool 9 4 6 3 20 6 rfl)
    · exact Or.inr (jump24_five_of_bool 9 4 6 3 20 18 rfl)
    · exact Or.inl (jump24_eq_of_bool 9 4 6 9 4 6 rfl)
    · exact Or.inl (jump24_eq_of_bool 9 4 6 9 4 18 rfl)
    · exact Or.inl (jump24_eq_of_bool 9 4 6 9 20 6 rfl)
    · exact Or.inl (jump24_eq_of_bool 9 4 6 9 20 18 rfl)
    · exact Or.inl (jump24_eq_of_bool 9 4 6 15 4 6 rfl)
    · exact Or.inl (jump24_eq_of_bool 9 4 6 15 4 18 rfl)
    · exact Or.inl (jump24_eq_of_bool 9 4 6 15 20 6 rfl)
    · exact Or.inl (jump24_eq_of_bool 9 4 6 15 20 18 rfl)
    · exact Or.inr (jump24_five_of_bool 9 4 6 21 4 6 rfl)
    · exact Or.inr (jump24_five_of_bool 9 4 6 21 4 18 rfl)
    · exact Or.inr (jump24_five_of_bool 9 4 6 21 20 6 rfl)
    · exact Or.inr (jump24_five_of_bool 9 4 6 21 20 18 rfl)
  rcases hnorm with h | h
  · exact HasSimpleThreeDecomp.transport (fun x => x)
      ⟨fun _ _ e => e, fun x => ⟨x, rfl⟩⟩ h normalizedOrder24
  · have invol : ∀ x : Fin 24, five24 (five24 x) = x := by decide
    have bij : IsBijective five24 := ⟨
      fun x y e => (invol x).symm.trans ((congrArg five24 e).trans (invol y)),
      fun x => ⟨five24 x, invol x⟩⟩
    exact HasSimpleThreeDecomp.transport five24 bij h normalizedOrder24

theorem gcdThreeOrder24Cayley (A : FinAbelianGroup) (S : SixRegCayley A)
    (a b c : Fin 24) (ha : Nat.gcd 24 a.val = 3) (hb : Nat.gcd 24 b.val = 4)
    (hc : Nat.gcd 24 c.val = 6) (coord : Fin 24 → Vertex A) (bij : IsBijective coord)
    (edges : ∀ x y, ModelAdj (jump24 a b c) x y ↔ CayleyAdj A S.gens (coord x) (coord y)) :
    HasThreeHamiltonDecomp A S :=
  HasSimpleThreeDecomp.transport coord bij edges (gcdThreeOrder24 a b c ha hb hc)

namespace Word

variable {V : Type}

def size : Word V → Nat
  | .point _ => 1
  | .cons _ p => p.size + 1

def nodes : Word V → List V
  | .point x => [x]
  | .cons x p => x :: p.nodes

def readAt : Word V → Nat → V
  | .point x, _ => x
  | .cons x _, 0 => x
  | .cons _ p, i + 1 => p.readAt i

theorem sizePos (p : Word V) : 0 < p.size := by cases p <;> simp [size]

theorem lengthNodes (p : Word V) : p.nodes.length = p.size := by
  induction p with
  | point x => rfl
  | cons x p ih => simp only [nodes, size, List.length_cons, ih]

theorem getNodes (p : Word V) (i : Nat) (h : i < p.nodes.length) :
    p.nodes[i] = p.readAt i := by
  induction p generalizing i with
  | point x =>
    have he : i = 0 := by simpa [nodes] using h
    subst i
    rfl
  | cons x p ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa [nodes] using h)

theorem readFirst (p : Word V) : p.readAt 0 = p.first := by cases p <;> rfl

theorem readLast (p : Word V) : p.readAt (p.size - 1) = p.last := by
  induction p with
  | point x => rfl
  | cons x p ih =>
    have hp := sizePos p
    have h : (cons x p).size - 1 = (p.size - 1) + 1 := by simp only [size]; omega
    rw [h]
    exact ih

def hit [DecidableEq V] (x y : V) : Nat := if y = x then 1 else 0

theorem massZero (p : Word V) : p.mass (fun _ => 0) = 0 := by
  induction p with
  | point _ => rfl
  | cons _ _ ih => simp [mass, ih]

theorem massCount [DecidableEq V] (p : Word V) (x : V) :
    p.mass (hit x) = p.nodes.count x := by
  induction p with
  | point y =>
    by_cases h : y = x <;> simp [nodes, mass, hit, h]
  | cons y p ih =>
    by_cases h : y = x <;> simp [nodes, mass, hit, h, ih, Nat.add_comm]

theorem enumeration {n : Nat} (p : Word (Fin n)) (one : ∀ x, p.mass (hit x) = 1) :
    p.size = n ∧ IsBijective (fun i : Fin n => p.readAt i.val) := by
  have hc (x : Fin n) : p.nodes.count x = 1 := (massCount p x).symm.trans (one x)
  have cover (x : Fin n) : x ∈ p.nodes :=
    List.count_pos_iff.mp (by rw [hc] <;> decide)
  have hn : p.nodes.Nodup := List.nodup_iff_count.mpr (fun x => Nat.le_of_eq (hc x))
  have lo := hn.length_le_of_subset (l₂ := List.finRange n) (fun {x} _ => List.mem_finRange x)
  have hi := (List.nodup_finRange n).length_le_of_subset (l₂ := p.nodes) (fun {x} _ => cover x)
  simp only [List.length_finRange, lengthNodes] at lo hi
  have hs : p.size = n := Nat.le_antisymm lo hi
  have hlen : p.nodes.length = n := (lengthNodes p).trans hs
  refine ⟨hs, ?_, ?_⟩
  · intro i j he
    have h₁ : i.val < p.nodes.length := by simpa only [hlen] using i.isLt
    have h₂ : j.val < p.nodes.length := by simpa only [hlen] using j.isLt
    apply Fin.ext
    apply List.nodup_iff_eq_of_getElem_eq.mp hn i.val j.val h₁ h₂
    simpa only [getNodes] using he
  · intro x
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (cover x)
    exact ⟨⟨i, by simpa only [hlen] using hi⟩, (getNodes p i hi).symm.trans he⟩

theorem insidePositive (p : Word V) (w : V → V → Nat) :
    0 < p.inside w ↔ ∃ i, i + 1 < p.size ∧ 0 < w (p.readAt i) (p.readAt (i + 1)) := by
  induction p with
  | point x => simp [inside, size]
  | cons x p ih =>
    constructor
    · intro h
      change 0 < w x p.first + p.inside w at h
      by_cases hp : 0 < w x p.first
      · refine ⟨0, Nat.succ_lt_succ (sizePos p), ?_⟩
        simpa only [readAt, readFirst] using hp
      · obtain ⟨i, hi, he⟩ := ih.mp (by omega)
        exact ⟨i + 1, Nat.succ_lt_succ hi, he⟩
    · rintro ⟨i, hi, he⟩
      change 0 < w x p.first + p.inside w
      cases i with
      | zero =>
        change 0 < w x (p.readAt 0) at he
        rw [readFirst] at he
        omega
      | succ i =>
        have h := ih.mpr ⟨i, Nat.lt_of_succ_lt_succ hi, he⟩
        omega

theorem closedPositive (p : Word V) (w : V → V → Nat) :
    0 < p.closed w ↔ ∃ i, i < p.size ∧
      0 < w (p.readAt i) (p.readAt ((i + 1) % p.size)) := by
  have hp := sizePos p
  constructor
  · intro h
    change 0 < p.inside w + w p.last p.first at h
    by_cases hi : 0 < p.inside w
    · obtain ⟨i, hil, he⟩ := (insidePositive p w).mp hi
      exact ⟨i, by omega, by simpa only [Nat.mod_eq_of_lt hil] using he⟩
    · refine ⟨p.size - 1, by omega, ?_⟩
      rw [show p.size - 1 + 1 = p.size by omega, Nat.mod_self, readFirst, readLast]
      omega
  · rintro ⟨i, hi, he⟩
    change 0 < p.inside w + w p.last p.first
    by_cases hil : i + 1 < p.size
    · rw [Nat.mod_eq_of_lt hil] at he
      have h := (insidePositive p w).mpr ⟨i, hil, he⟩
      omega
    · rw [show i + 1 = p.size by omega, Nat.mod_self, readFirst] at he
      rw [show i = p.size - 1 by omega, readLast] at he
      omega

theorem forwardArrow [DecidableEq V] (p : Word V) (f : V → V)
    (follows : ∀ w, p.closed w = p.mass (fun u => w u (f u))) (x : V) :
    p.closed (arrow x (f x)) = p.mass (hit x) := by
  rw [follows]
  apply congrArg p.mass
  funext z
  by_cases h : z = x <;> simp [arrow, hit, h]

theorem reverseArrow [DecidableEq V] (p : Word V) (x y : V) :
    p.reverse.closed (arrow x y) = p.closed (arrow y x) := by
  rw [p.reverseClosed]
  apply congrArg p.closed
  funext u v
  simp [arrow, and_comm]

end Word

theorem finThree (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
  (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i

def edgeHit {n : Nat} (u v x y : Fin n) : Nat :=
  if SameUndirEdge u v x y then 1 else 0

theorem edgeHitPos {n : Nat} (u v x y : Fin n) :
    0 < edgeHit u v x y ↔ SameUndirEdge u v x y := by
  by_cases h : SameUndirEdge u v x y <;> simp [edgeHit, h]

def totalThree (f : Fin 3 → Nat) := f 0 + f 1 + f 2

theorem wordsGiveDecomposition {n : Nat} (hn : 3 ≤ n) (adj : Fin n → Fin n → Prop)
    [DecidableRel adj] (p : Fin 3 → Word (Fin n))
    (one : ∀ c x, (p c).mass (Word.hit x) = 1)
    (partition : ∀ u v, totalThree (fun c => (p c).closed (edgeHit u v)) =
      if adj u v then 1 else 0) : HasSimpleThreeDecomp n adj := by
  let f (c : Fin 3) (i : Fin n) := (p c).readAt i.val
  have enumeration (c : Fin 3) := (p c).enumeration (one c)
  have occurs (c : Fin 3) (u v : Fin n) :
      0 < (p c).closed (edgeHit u v) ↔
      ∃ i : Fin n, SameUndirEdge u v (f c i) (f c (cycNext (by omega) i)) := by
    have h := (p c).closedPositive (edgeHit u v)
    rw [(enumeration c).1] at h
    constructor
    · intro he
      obtain ⟨i, hi, hu⟩ := h.mp he
      exact ⟨⟨i, hi⟩, (edgeHitPos ..).mp hu⟩
    · rintro ⟨i, hi⟩
      exact h.mpr ⟨i.val, i.isLt, (edgeHitPos ..).mpr hi⟩
  refine ⟨{ n_ge_three := hn, cyc := f, is_ham := ?_,
            edge_disjoint := ?_, edge_cover := ?_ }⟩
  · intro c
    refine ⟨hn, (enumeration c).2, ?_⟩
    intro i
    let x := f c i
    let y := f c (cycNext (by omega) i)
    have hp := (occurs c x y).mpr ⟨i, SameUndirEdge.refl x y⟩
    change adj x y
    apply Classical.byContradiction
    intro ha
    have he := partition x y
    rw [ite_eq_right ha] at he
    dsimp only [totalThree] at he
    rcases finThree c with e | e | e <;> rw [e] at hp <;> omega
  · intro c d hcd i j hsame
    let x := f c i
    let y := f c (cycNext (by omega) i)
    have hc := (occurs c x y).mpr ⟨i, SameUndirEdge.refl x y⟩
    have hd := (occurs d x y).mpr ⟨j, hsame⟩
    have he : totalThree (fun a => (p a).closed (edgeHit x y)) ≤ 1 := by
      rw [partition]
      split <;> decide
    dsimp only [totalThree] at he
    rcases finThree c with e | e | e <;> rcases finThree d with g | g | g <;>
      rw [e] at hc <;> rw [g] at hd <;> first | exact hcd (e.trans g.symm) | omega
  · intro u v huv
    have he := partition u v
    rw [ite_eq_left huv] at he
    dsimp only [totalThree] at he
    have hp : ∃ c : Fin 3, 0 < (p c).closed (edgeHit u v) := by
      by_cases h0 : 0 < (p 0).closed (edgeHit u v)
      · exact ⟨0, h0⟩
      · by_cases h1 : 0 < (p 1).closed (edgeHit u v)
        · exact ⟨1, h1⟩
        · exact ⟨2, by omega⟩
    obtain ⟨c, hc⟩ := hp
    obtain ⟨i, hi⟩ := (occurs c u v).mp hc
    exact ⟨c, i, hi⟩

theorem enoughOrigins {V : Type} {n : Nat} (choices : Fin n → V)
    (inj : Function.Injective choices) (forbidden : List V) (hs : forbidden.length < n) :
    ∃ i, choices i ∉ forbidden := by
  apply Classical.byContradiction
  intro hn
  let xs := (List.finRange n).map choices
  have hnd : xs.Nodup := by
    change ((List.finRange n).map choices).Pairwise (· ≠ ·)
    apply List.pairwise_map.2
    exact List.Pairwise.imp (fun {i j} h e => h (inj e)) (List.nodup_finRange n)
  have hsub : xs ⊆ forbidden := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact Classical.byContradiction (fun h => hn ⟨i, h⟩)
  have hle := hnd.length_le_of_subset hsub
  simp only [xs, List.length_map, List.length_finRange] at hle
  omega

local instance (A : FinAbelianGroup) : Std.Associative A.add := ⟨A.add_assoc⟩
local instance (A : FinAbelianGroup) : Std.Commutative A.add := ⟨A.add_comm⟩

theorem multipleAdd (A : FinAbelianGroup) (s : Vertex A) (p q : Nat) :
    multiple A s (p + q) = A.add (multiple A s p) (multiple A s q) := by
  induction q with
  | zero => exact (A.add_zero _).symm
  | succ q ih =>
    change A.add (multiple A s (p + q)) s = A.add (multiple A s p) (A.add (multiple A s q) s)
    rw [ih, A.add_assoc]

theorem multipleMul (A : FinAbelianGroup) (s : Vertex A) (p q : Nat) :
    multiple A (multiple A s p) q = multiple A s (p * q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ, multipleAdd A s (p * q) p]
    change A.add (multiple A (multiple A s p) q) (multiple A s p) = _
    rw [ih]

theorem directionZero (A : FinAbelianGroup) (s : Vertex A) : InDirection A s A.zero :=
  ⟨0, 0, by simp [multiple, A.neg_zero, A.zero_add]⟩

theorem directionSelf (A : FinAbelianGroup) (s : Vertex A) : InDirection A s s :=
  ⟨1, 0, by simp [multiple, A.neg_zero, A.zero_add, A.add_zero]⟩

theorem directionAdd {A : FinAbelianGroup} {s x y : Vertex A}
    (hx : InDirection A s x) (hy : InDirection A s y) : InDirection A s (A.add x y) := by
  obtain ⟨i, j, ex⟩ := hx
  obtain ⟨k, l, ey⟩ := hy
  refine ⟨i + k, j + l, ?_⟩
  rw [ex, ey, multipleAdd, multipleAdd, A.neg_add]
  ac_rfl

theorem directionNeg {A : FinAbelianGroup} {s x : Vertex A}
    (hx : InDirection A s x) : InDirection A s (A.neg x) := by
  obtain ⟨i, j, ex⟩ := hx
  exact ⟨j, i, by rw [ex, A.neg_add, A.neg_neg, A.add_comm]⟩

theorem directionMultiple {A : FinAbelianGroup} {s x : Vertex A}
    (hx : InDirection A s x) (n : Nat) : InDirection A s (multiple A x n) := by
  induction n with
  | zero => exact directionZero A s
  | succ k ih => exact directionAdd ih hx

theorem directionTrans {A : FinAbelianGroup} {s x y : Vertex A}
    (hx : InDirection A s x) (hy : InDirection A x y) : InDirection A s y := by
  obtain ⟨p, q, rfl⟩ := hy
  exact directionAdd (directionMultiple hx p) (directionNeg (directionMultiple hx q))

theorem finiteRepeat {n : Nat} (f : Fin (n + 1) → Fin n) :
    ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j := by
  apply Classical.byContradiction
  intro h
  have hinj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    have hn1 : ¬ i.val < j.val := fun hij => h ⟨i, j, hij, he⟩
    have hn2 : ¬ j.val < i.val := fun hji => h ⟨j, i, hji, he.symm⟩
    omega
  obtain ⟨i, hi⟩ := enoughOrigins f hinj (List.finRange n) (by simp)
  exact hi (List.mem_finRange (f i))

theorem leastNatural (P : Nat → Prop) (ex : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  have find (r : Nat) : P r → ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro hr
      by_cases h : ∃ j, j < r ∧ P j
      · obtain ⟨j, hj, hp⟩ := h
        exact ih j hj hp
      · exact ⟨r, hr, fun j hj => Nat.le_of_not_lt (fun he => h ⟨j, he, hj⟩)⟩
  obtain ⟨r, hr⟩ := ex
  exact find r hr

theorem periodExists (A : FinAbelianGroup) (s : Vertex A) :
    ∃ m, (0 < m ∧ multiple A s m = A.zero) ∧
      ∀ k, (0 < k ∧ multiple A s k = A.zero) → m ≤ k := by
  apply leastNatural
  obtain ⟨i, j, hij, he⟩ := finiteRepeat (n := A.order) (fun i => multiple A s i.val)
  refine ⟨j.val - i.val, by omega, ?_⟩
  apply A.add_left_cancel (x := multiple A s i.val)
  rw [← multipleAdd, show i.val + (j.val - i.val) = j.val by omega, A.add_zero]
  exact he.symm

theorem multipleZero (A : FinAbelianGroup) (n : Nat) : multiple A A.zero n = A.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp [multiple, ih, A.zero_add]

theorem reduceMultiple {A : FinAbelianGroup} {s : Vertex A} {m : Nat}
    (hm : multiple A s m = A.zero) (k : Nat) :
    multiple A s (k % m) = multiple A s k := by
  calc
    multiple A s (k % m) = A.add (multiple A s (m * (k / m))) (multiple A s (k % m)) := by
      rw [← multipleMul, hm, multipleZero, A.zero_add]
    _ = multiple A s k := by rw [← multipleAdd, Nat.div_add_mod]

theorem directionRepresentatives {A : FinAbelianGroup} {s : Vertex A} {m : Nat}
    (hm : 0 < m) (hz : multiple A s m = A.zero) (v : Vertex A) :
    InDirection A s v ↔ ∃ i : Fin m, v = multiple A s i.val := by
  constructor
  · rintro ⟨p, q, he⟩
    let k := m - q % m
    have hlt := Nat.mod_lt q hm
    have hh : A.neg (multiple A s q) = multiple A s k := by
      apply A.add_left_cancel (x := multiple A s q)
      rw [A.add_right_neg, ← reduceMultiple hz q, ← multipleAdd]
      have e : q % m + k = m := by dsimp [k]; omega
      rw [e, hz]
    refine ⟨⟨(p + k) % m, Nat.mod_lt _ hm⟩, ?_⟩
    change v = multiple A s ((p + k) % m)
    rw [reduceMultiple hz, he, hh, multipleAdd]
  · rintro ⟨i, rfl⟩
    exact directionMultiple (directionSelf A s) i.val

theorem multipleInjective {A : FinAbelianGroup} {s : Vertex A} {m : Nat}
    (minimal : ∀ k, (0 < k ∧ multiple A s k = A.zero) → m ≤ k) :
    Function.Injective (fun i : Fin m => multiple A s i.val) := by
  have separate (i j : Fin m) (lt : i.val < j.val) (eq : multiple A s i.val = multiple A s j.val) :
      False := by
    have hz : multiple A s (j.val - i.val) = A.zero := by
      apply A.add_left_cancel (x := multiple A s i.val)
      rw [← multipleAdd, show i.val + (j.val - i.val) = j.val by omega, A.add_zero]
      exact eq.symm
    have hh := minimal _ ⟨by omega, hz⟩
    have hj := j.isLt
    omega
  intro i j eq
  have h₁ : ¬ i.val < j.val := fun h => separate i j h eq
  have h₂ : ¬ j.val < i.val := fun h => separate j i h eq.symm
  exact Fin.ext (by omega)

def orbitWord (A : FinAbelianGroup) (s x : Vertex A) : Nat → Word (Vertex A)
  | 0 => .point x
  | k + 1 => .cons x (orbitWord A s (A.add x s) k)

theorem orbitSize (A : FinAbelianGroup) (s x : Vertex A) (k : Nat) :
    (orbitWord A s x k).size = k + 1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [orbitWord, Word.size, ih]

theorem orbitFirst (A : FinAbelianGroup) (s x : Vertex A) (k : Nat) :
    (orbitWord A s x k).first = x := by cases k <;> rfl

theorem orbitRead (A : FinAbelianGroup) (s x : Vertex A) (k i : Nat) (hi : i ≤ k) :
    (orbitWord A s x k).readAt i = A.add x (multiple A s i) := by
  induction k generalizing i x with
  | zero =>
    have he : i = 0 := by omega
    subst i
    exact (A.add_zero x).symm
  | succ k ih =>
    cases i with
    | zero => exact (A.add_zero x).symm
    | succ i =>
      change (orbitWord A s (A.add x s) k).readAt i = A.add x (A.add (multiple A s i) s)
      rw [ih _ _ (by omega)]
      ac_rfl

theorem orbitWeight (A : FinAbelianGroup) (s x : Vertex A) (k : Nat)
    (w : Vertex A → Vertex A → Nat) :
    let p := orbitWord A s x k
    p.inside w + w p.last (A.add p.last s) = p.mass (fun u => w u (A.add u s)) := by
  induction k generalizing x with
  | zero => simp [orbitWord, Word.inside, Word.last, Word.mass]
  | succ k ih =>
    simp only [orbitWord, Word.inside, Word.last, Word.mass, orbitFirst]
    have h := ih (A.add x s)
    dsimp only at h
    omega

theorem cosetWord (A : FinAbelianGroup) (s x : Vertex A) :
    ∃ p : Word (Vertex A),
      (∀ v, p.mass (Word.hit v) = 1 ↔ InSameCoset A s x v) ∧
      (∀ v, p.mass (Word.hit v) ≤ 1) ∧
      ∀ w, p.closed w = p.mass (fun u => w u (A.add u s)) := by
  obtain ⟨m, ⟨hm, hz⟩, minimal⟩ := periodExists A s
  let p := orbitWord A s x (m - 1)
  have hs : p.size = m := by
    change (orbitWord A s x (m - 1)).size = m
    rw [orbitSize]
    omega
  have hl := (Word.lengthNodes p).trans hs
  have hr (i : Nat) (hi : i < m) : p.readAt i = A.add x (multiple A s i) :=
    orbitRead A s x _ i (by omega)
  have hn : p.nodes.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj he
    have ib : i < m := by simpa only [hl] using hi
    have jb : j < m := by simpa only [hl] using hj
    have e : A.add x (multiple A s i) = A.add x (multiple A s j) :=
      (hr i ib).symm.trans ((Word.getNodes p i hi).symm.trans
        (he.trans ((Word.getNodes p j hj).trans (hr j jb))))
    have ee := @multipleInjective A s m minimal ⟨i, ib⟩ ⟨j, jb⟩ (A.add_left_cancel e)
    exact congrArg Fin.val ee
  have member (v : Vertex A) : v ∈ p.nodes ↔ InSameCoset A s x v := by
    constructor
    · intro hv
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hv
      have hib : i < m := by simpa only [hl] using hi
      refine ⟨multiple A s i, directionMultiple (directionSelf A s) i, ?_⟩
      exact (hr i hib).symm.trans ((Word.getNodes p i hi).symm.trans he)
    · rintro ⟨u, hu, he⟩
      obtain ⟨i, hi⟩ := (directionRepresentatives hm hz u).mp hu
      have hib : i.val < p.nodes.length := by simpa only [hl] using i.isLt
      apply List.mem_iff_getElem.mpr
      exact ⟨i.val, hib, (Word.getNodes p i.val hib).trans
        ((hr i.val i.isLt).trans ((congrArg (A.add x) hi.symm).trans he))⟩
  have closedEdge : A.add p.last s = p.first := by
    rw [← p.readLast, hs, hr _ (by omega)]
    change A.add (A.add x (multiple A s (m - 1))) s = (orbitWord A s x (m - 1)).first
    rw [orbitFirst, A.add_assoc]
    change A.add x (multiple A s ((m - 1) + 1)) = x
    rw [show (m - 1) + 1 = m by omega, hz, A.add_zero]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro v
    rw [Word.massCount, hn.count, ← member]
    by_cases h : v ∈ p.nodes <;> simp [h]
  · intro v
    rw [Word.massCount]
    exact List.nodup_iff_count.mp hn v
  · intro w
    have h := orbitWeight A s x (m - 1) w
    change p.inside w + w p.last (A.add p.last s) = _ at h
    change p.inside w + w p.last p.first = _
    simpa only [closedEdge] using h

structure StarCuts (V : Type) where
  x : V
  y : V
  u : V
  v : V

namespace StarCuts

variable {V : Type}

def cuts (t : StarCuts V) (f : V → V) (w : V → V → Nat) : Nat :=
  w t.x (f t.x) + w t.y (f t.y) + w t.u (f t.u) + w t.v (f t.v)

def joins (t : StarCuts V) (f : V → V) (w : V → V → Nat) : Nat :=
  w t.x t.y + w (f t.x) (f t.y) + w t.u t.v + w (f t.u) (f t.v)

theorem assemble [DecidableEq V] (t : StarCuts V) (f : V → V) (noTwo : ∀ z, f (f z) ≠ z)
    (p a b : Word V) (fp : ∀ w, p.closed w = p.mass (fun z => w z (f z)))
    (fa : ∀ w, a.closed w = a.mass (fun z => w z (f z)))
    (fb : ∀ w, b.closed w = b.mass (fun z => w z (f z)))
    (one : ∀ z, p.mass (Word.hit z) + a.mass (Word.hit z) + b.mass (Word.hit z) = 1)
    (px : p.mass (Word.hit t.x) = 1) (ay : a.mass (Word.hit t.y) = 1)
    (pu : p.mass (Word.hit t.u) = 1) (bv : b.mass (Word.hit t.v) = 1) (sep : t.x ≠ t.u) :
    ∃ result base : Word V,
      (∀ z, result.mass (Word.hit z) = 1) ∧ (∀ z, base.mass (Word.hit z) = 1) ∧
      ∀ w, (∀ i j, w i j = w j i) → result.closed w + t.cuts f w =
        base.mass (fun z => w z (f z)) + t.joins f w := by
  let l := JoinTree.link (.leaf p) (.leaf a.reverse) t.x (f t.x) (f t.y) t.y
  let tree := JoinTree.link l (.leaf b.reverse) t.u (f t.u) (f t.v) t.v
  have h₁ := (p.forwardArrow f fp t.x).trans px
  have h₂ := (a.reverseArrow (f t.y) t.y).trans ((a.forwardArrow f fa t.y).trans ay)
  have h₃ := (p.forwardArrow f fp t.u).trans pu
  have h₄ := (b.reverseArrow (f t.v) t.v).trans ((b.forwardArrow f fb t.v).trans bv)
  have hr : ¬ (f t.y = t.u ∧ t.y = f t.u) := by
    rintro ⟨h, k⟩
    exact noTwo t.y ((congrArg f h).trans k.symm)
  have legal : tree.Legal := by
    refine ⟨⟨True.intro, True.intro, ?_, ?_⟩, True.intro, ?_, ?_⟩
    · change 0 < p.closed (Word.arrow t.x (f t.x))
      omega
    · change 0 < a.reverse.closed (Word.arrow (f t.y) t.y)
      omega
    · change 0 + 0 + Word.arrow t.u (f t.u) t.x (f t.x) + Word.arrow t.u (f t.u) (f t.y) t.y <
        p.closed (Word.arrow t.u (f t.u)) + a.reverse.closed (Word.arrow t.u (f t.u))
      have e₁ : Word.arrow t.u (f t.u) t.x (f t.x) = 0 :=
        ite_eq_right (fun h => sep h.1)
      have e₂ : Word.arrow t.u (f t.u) (f t.y) t.y = 0 := ite_eq_right hr
      omega
    · change 0 < b.reverse.closed (Word.arrow (f t.v) t.v)
      omega
  obtain ⟨q, qv, qe⟩ := tree.realize legal
  refine ⟨q, (p.follow a).follow b, ?_, ?_, ?_⟩
  · intro z
    simpa only [qv, tree, l, JoinTree.vertices, Word.massReverse] using one z
  · intro z
    simpa only [Word.massFollow] using one z
  · intro w hw
    have hh := qe w
    simp only [tree, l, JoinTree.original, JoinTree.inserted, JoinTree.removed,
      Nat.zero_add, Nat.add_zero, Word.reverseClosedSymm a w hw, Word.reverseClosedSymm b w hw,
      fp w, fa w, fb w] at hh
    rw [hw (f t.y) t.y, hw (f t.v) t.v, hw (f t.y) (f t.x), hw (f t.v) (f t.u)] at hh
    simp only [cuts, joins, Word.massFollow]
    omega

end StarCuts

def quotientCuts {V : Type} (F : Fin 3 → V → V) (o p q : V) (d : Fin 3) : StarCuts V :=
  if d = 0 then ⟨o, F 1 o, F 2 p, p⟩
  else if d = 1 then ⟨o, F 0 o, F 2 q, q⟩
  else ⟨p, F 0 p, q, F 1 q⟩

private def mark (i j : Nat) : Nat := if i = j then 1 else 0

theorem quotientCutLabels : ∀ d : Fin 3,
    let t := quotientCuts planeStep 0 2 7 d
    t.x ≠ t.u ∧ planeLabel d t.x = planeLabel d t.u ∧
    ∀ z, mark (planeLabel d t.x) (planeLabel d z) +
      mark (planeLabel d t.y) (planeLabel d z) + mark (planeLabel d t.v) (planeLabel d z) = 1 := by
  decide

theorem squareWeights (A : FinAbelianGroup) (s : Fin 3 → Vertex A) (o p q : Vertex A)
    (w : Vertex A → Vertex A → Nat) (hw : ∀ i j, w i j = w j i) :
    let F := fun d x => A.add x (s d)
    totalThree (fun d => (quotientCuts F o p q d).cuts (F d) w) =
    totalThree (fun d => (quotientCuts F o p q d).joins (F d) w) := by
  simp [totalThree, quotientCuts, StarCuts.cuts, StarCuts.joins,
    rectangle, hw, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem Triple.adjIffEdge {A : FinAbelianGroup} {S : SixRegCayley A} (P : Triple A S)
    (u v : Vertex A) : CayleyAdj A S.gens u v ↔
    ∃ d x, SameUndirEdge u v x (A.add x (P.dir d)) := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨d, h | h⟩ := (P.support _).1 ⟨i, rfl⟩
    · rw [h] at hi
      exact ⟨d, u, Or.inl ⟨rfl, hi.symm⟩⟩
    · rw [h] at hi
      refine ⟨d, v, Or.inr ⟨?_, rfl⟩⟩
      rw [← hi, A.add_assoc, A.add_left_neg, A.add_zero]
  · rintro ⟨d, x, h⟩
    obtain ⟨i, hi⟩ := (P.support (P.dir d)).2 ⟨d, Or.inl rfl⟩
    have step : CayleyAdj A S.gens x (A.add x (P.dir d)) := ⟨i, congrArg (A.add x) hi⟩
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simpa only [hu, hv] using step
    · simpa only [hu, hv] using S.adj_symm step

theorem threeSquareLift {A : FinAbelianGroup} {S : SixRegCayley A} (P : Triple A S)
    (pi : Vertex A → Fin 9) (onto : ∀ t, ∃ z, pi z = t)
    (move : ∀ d x, pi (A.add x (P.dir d)) = planeStep d (pi x))
    (line : ∀ d x y, InSameCoset A (P.dir d) x y ↔ planeLabel d (pi x) = planeLabel d (pi y)) :
    HasThreeHamiltonDecomp A S := by
  classical
  obtain ⟨o, ho⟩ := onto 0
  obtain ⟨p, hh⟩ := onto 2
  obtain ⟨q, hq⟩ := onto 7
  let F (d : Fin 3) (x : Vertex A) := A.add x (P.dir d)
  let T := quotientCuts F o p q
  let D := quotientCuts planeStep 0 2 7
  have liftData (d : Fin 3) :
      pi (T d).x = (D d).x ∧ pi (T d).y = (D d).y ∧
      pi (T d).u = (D d).u ∧ pi (T d).v = (D d).v := by
    rcases finThree d with rfl | rfl | rfl <;>
      simp [T, D, quotientCuts, F, move, ho, hh, hq]
  have noTwo (d : Fin 3) (z : Vertex A) : F d (F d z) ≠ z := by
    intro h
    change A.add (A.add z (P.dir d)) (P.dir d) = z at h
    rw [A.add_assoc] at h
    have he := A.add_left_cancel (h.trans (A.add_zero z).symm)
    exact P.opposite d d (A.add_left_cancel (he.trans (A.add_right_neg (P.dir d)).symm))
  have assemble (d : Fin 3) :
      ∃ result base : Word (Vertex A),
        (∀ z, result.mass (Word.hit z) = 1) ∧ (∀ z, base.mass (Word.hit z) = 1) ∧
        ∀ w, (∀ i j, w i j = w j i) → result.closed w + (T d).cuts (F d) w =
          base.mass (fun z => w z (F d z)) + (T d).joins (F d) w := by
    have row (x : Vertex A) :
        ∃ c : Word (Vertex A),
          (∀ z, c.mass (Word.hit z) = mark (planeLabel d (pi x)) (planeLabel d (pi z))) ∧
          ∀ w, c.closed w = c.mass (fun z => w z (F d z)) := by
      obtain ⟨c, cm, cap, cw⟩ := cosetWord A (P.dir d) x
      refine ⟨c, ?_, cw⟩
      intro z
      by_cases hz : planeLabel d (pi x) = planeLabel d (pi z)
      · exact ((cm z).2 ((line d x z).2 hz)).trans (ite_eq_left hz).symm
      · have hn : c.mass (Word.hit z) ≠ 1 := fun he => hz ((line d x z).1 ((cm z).1 he))
        have bound := cap z
        simp only [mark, ite_eq_right hz]
        omega
    obtain ⟨c, cm, cw⟩ := row (T d).x
    obtain ⟨a, am, aw⟩ := row (T d).y
    obtain ⟨b, bm, bw⟩ := row (T d).v
    obtain ⟨lx, ly, lu, lv⟩ := liftData d
    obtain ⟨sep, eq, cover⟩ := quotientCutLabels d
    apply (T d).assemble (F d) (noTwo d) c a b cw aw bw
    · intro z
      rw [cm, am, bm, lx, ly, lv]
      exact cover (pi z)
    · rw [cm, mark]; exact ite_eq_left rfl
    · rw [am, mark]; exact ite_eq_left rfl
    · rw [cm, lx, lu]
      exact ite_eq_left eq
    · rw [bm, mark]; exact ite_eq_left rfl
    · exact fun he => sep (lx.symm.trans ((congrArg pi he).trans lu))
  let result (d : Fin 3) := Classical.choose (assemble d)
  let base (d : Fin 3) := Classical.choose (Classical.choose_spec (assemble d))
  have data (d : Fin 3) := Classical.choose_spec (Classical.choose_spec (assemble d))
  have allWeights (w : Vertex A → Vertex A → Nat) (hw : ∀ i j, w i j = w j i) :
      totalThree (fun d => (result d).closed w) =
        totalThree (fun d => (base d).mass (fun z => w z (F d z))) := by
    have eq (d : Fin 3) : (result d).closed w + (T d).cuts (F d) w =
        (base d).mass (fun z => w z (F d z)) + (T d).joins (F d) w := (data d).2.2 w hw
    have bal : totalThree (fun d => (T d).cuts (F d) w) =
        totalThree (fun d => (T d).joins (F d) w) := squareWeights A P.dir o p q w hw
    have e₀ := eq 0
    have e₁ := eq 1
    have e₂ := eq 2
    dsimp only [totalThree] at bal ⊢
    omega
  have size : 3 ≤ A.order := by
    let xs := (List.finRange 3).map P.dir
    have nod : xs.Nodup :=
      List.pairwise_map.2 (List.Pairwise.imp (fun h e => h (P.injective e)) (List.nodup_finRange 3))
    have hle := nod.length_le_of_subset (l₂ := List.finRange A.order) (fun {v} _ => List.mem_finRange v)
    simpa only [xs, List.length_map, List.length_finRange] using hle
  apply wordsGiveDecomposition size (CayleyAdj A S.gens) result (fun d => (data d).1)
  intro u v
  have symm (x y : Vertex A) : edgeHit u v x y = edgeHit u v y x := by
    have hf : SameUndirEdge u v x y ↔ SameUndirEdge u v y x := by
      constructor <;> intro h <;> exact SameUndirEdge.comm (SameUndirEdge.symm_pair (SameUndirEdge.comm h))
    simp only [edgeHit, hf]
  rw [allWeights _ symm]
  by_cases h : CayleyAdj A S.gens u v
  · obtain ⟨d, x, he⟩ := (P.adjIffEdge u v).1 h
    have initial (k : Fin 3) : (base k).mass (fun z => edgeHit u v z (F k z)) =
        if k = d then 1 else 0 := by
      by_cases hk : k = d
      · subst k
        have ef : (fun z => edgeHit u v z (F d z)) = Word.hit x := by
          funext z
          by_cases hz : z = x
          · subst z
            simp [edgeHit, Word.hit, F, he]
          · have hs : ¬ SameUndirEdge u v z (F d z) := by
              intro hzv
              exact hz (P.positiveEdgeUnique (edgeTrans (SameUndirEdge.comm hzv) he)).2
            simp [edgeHit, Word.hit, hs, hz]
        rw [ef, ite_eq_left rfl]
        exact (data d).2.1 x
      · have ef : (fun z => edgeHit u v z (F k z)) = fun _ => 0 := by
          funext z
          have hs : ¬ SameUndirEdge u v z (F k z) := by
            intro hzv
            exact hk (P.positiveEdgeUnique (edgeTrans (SameUndirEdge.comm hzv) he)).1
          exact ite_eq_right hs
        rw [ef, Word.massZero, ite_eq_right hk]
    rw [ite_eq_left h]
    dsimp only [totalThree]
    rw [initial 0, initial 1, initial 2]
    rcases finThree d with rfl | rfl | rfl <;> decide
  · have initial (k : Fin 3) : (base k).mass (fun z => edgeHit u v z (F k z)) = 0 := by
      have ef : (fun z => edgeHit u v z (F k z)) = fun _ => 0 := by
        funext z
        exact ite_eq_right (fun he => h ((P.adjIffEdge u v).2 ⟨k, z, he⟩))
      rw [ef, Word.massZero]
    simp only [totalThree, initial, ite_eq_right h]

theorem cosetRefl (A : FinAbelianGroup) (s x : Vertex A) : InSameCoset A s x x :=
  ⟨A.zero, directionZero A s, A.add_zero x⟩

theorem cosetSymm {A : FinAbelianGroup} {s x y : Vertex A} (h : InSameCoset A s x y) :
    InSameCoset A s y x := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨A.neg t, directionNeg ht, by rw [A.add_assoc, A.add_right_neg, A.add_zero]⟩

theorem cosetTrans {A : FinAbelianGroup} {s x y z : Vertex A}
    (h : InSameCoset A s x y) (g : InSameCoset A s y z) : InSameCoset A s x z := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := g
  exact ⟨A.add a b, directionAdd ha hb, (A.add_assoc ..).symm⟩

theorem cosetAdd {A : FinAbelianGroup} {s x y u v : Vertex A}
    (h : InSameCoset A s x y) (g : InSameCoset A s u v) :
    InSameCoset A s (A.add x u) (A.add y v) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := g
  exact ⟨A.add a b, directionAdd ha hb, by ac_rfl⟩

theorem cosetZero {A : FinAbelianGroup} {s x : Vertex A} :
    InSameCoset A s A.zero x ↔ InDirection A s x := by
  constructor
  · rintro ⟨t, ht, he⟩
    rw [A.zero_add] at he
    exact he ▸ ht
  · intro h
    exact ⟨x, h, A.zero_add x⟩

def PairSpan (A : FinAbelianGroup) (s t x : Vertex A) : Prop :=
  ∃ y z, InDirection A s y ∧ InDirection A t z ∧ x = A.add y z

theorem pairSpanAdd {A : FinAbelianGroup} {s t x y : Vertex A}
    (hx : PairSpan A s t x) (hy : PairSpan A s t y) : PairSpan A s t (A.add x y) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  obtain ⟨c, d, hc, hd, rfl⟩ := hy
  exact ⟨A.add a c, A.add b d, directionAdd ha hc, directionAdd hb hd, by ac_rfl⟩

def PairwiseGenerates {A : FinAbelianGroup} {S : SixRegCayley A} (P : Triple A S) : Prop :=
  ∀ i x, ComplementMember A S (P.dir i) x

theorem pairCovers {A : FinAbelianGroup} {S : SixRegCayley A} {P : Triple A S}
    (generate : PairwiseGenerates P) {i j : Fin 3} (ne : i ≠ j) (x : Vertex A) :
    PairSpan A (P.dir i) (P.dir j) x := by
  have third : ∀ m n : Fin 3, m ≠ n → ∃ k, ∀ r, r ≠ k → r = m ∨ r = n := by decide
  obtain ⟨k, hk⟩ := third i j ne
  have left {v} (hv : InDirection A (P.dir i) v) : PairSpan A (P.dir i) (P.dir j) v :=
    ⟨v, A.zero, hv, directionZero A _, (A.add_zero v).symm⟩
  have right {v} (hv : InDirection A (P.dir j) v) : PairSpan A (P.dir i) (P.dir j) v :=
    ⟨A.zero, v, directionZero A _, hv, (A.zero_add v).symm⟩
  have h := generate k x
  induction h with
  | zero => exact left (directionZero A _)
  | step r _ hpos hneg ih =>
    apply pairSpanAdd ih
    obtain ⟨d, he | he⟩ := (P.support _).1 ⟨r, rfl⟩
    · have hd : d ≠ k := fun eq => hpos (he.trans (congrArg P.dir eq))
      rcases hk d hd with eq | eq
      · simpa only [he, eq] using left (directionSelf A (P.dir i))
      · simpa only [he, eq] using right (directionSelf A (P.dir j))
    · have hd : d ≠ k := fun eq => hneg (he.trans (congrArg (fun a => A.neg (P.dir a)) eq))
      rcases hk d hd with eq | eq
      · simpa only [he, eq] using left (directionNeg (directionSelf A (P.dir i)))
      · simpa only [he, eq] using right (directionNeg (directionSelf A (P.dir j)))

structure CosetChart (A : FinAbelianGroup) (s t : Vertex A) where
  size : Nat
  pos : 0 < size
  label : Vertex A → Fin size
  onto : ∀ i, ∃ x, label x = i
  same : ∀ x y, label x = label y ↔ InSameCoset A s x y
  scalar : ∀ k, (label (multiple A t k)).val = k % size
  plus : ∀ x y, (label (A.add x y)).val = ((label x).val + (label y).val) % size

theorem cosetChartExists (A : FinAbelianGroup) (s t : Vertex A)
    (span : ∀ x, PairSpan A s t x) : Nonempty (CosetChart A s t) := by
  obtain ⟨ord, ⟨hord, hz⟩, _⟩ := periodExists A t
  have ex : ∃ n, 0 < n ∧ InDirection A s (multiple A t n) :=
    ⟨ord, hord, by rw [hz]; exact directionZero A s⟩
  obtain ⟨m, ⟨hm, hms⟩, least⟩ := leastNatural _ ex
  have reduce (k : Nat) : InSameCoset A s (multiple A t (k % m)) (multiple A t k) := by
    refine ⟨multiple A (multiple A t m) (k / m), directionMultiple hms _, ?_⟩
    rw [multipleMul, ← multipleAdd, Nat.mod_add_div]
  have separate (i j : Fin m) (lt : i.val < j.val)
      (h : InSameCoset A s (multiple A t i.val) (multiple A t j.val)) : False := by
    obtain ⟨v, hv, he⟩ := h
    have eq : v = multiple A t (j.val - i.val) := by
      apply A.add_left_cancel (x := multiple A t i.val)
      rw [he, ← multipleAdd, show i.val + (j.val - i.val) = j.val by omega]
    have hmin := least (j.val - i.val) ⟨by omega, eq ▸ hv⟩
    have hj := j.isLt
    omega
  have unique (i j : Fin m) (h : InSameCoset A s (multiple A t i.val) (multiple A t j.val)) :
      i = j := by
    have hi : ¬ i.val < j.val := fun lt => separate i j lt h
    have hj : ¬ j.val < i.val := fun lt => separate j i lt (cosetSymm h)
    exact Fin.ext (by omega)
  have hit (x : Vertex A) : ∃ i : Fin m, InSameCoset A s (multiple A t i.val) x := by
    obtain ⟨v, w, hv, hw, he⟩ := span x
    obtain ⟨j, hj⟩ := (directionRepresentatives hord hz w).mp hw
    refine ⟨⟨j.val % m, Nat.mod_lt _ hm⟩, cosetTrans (reduce j.val) ?_⟩
    exact ⟨v, hv, by rw [← hj, A.add_comm w v, ← he]⟩
  let lab (x : Vertex A) := Classical.choose (hit x)
  have rep (x : Vertex A) : InSameCoset A s (multiple A t (lab x).val) x :=
    Classical.choose_spec (hit x)
  have scalar (k : Nat) : (lab (multiple A t k)).val = k % m :=
    congrArg Fin.val (unique (lab (multiple A t k)) ⟨k % m, Nat.mod_lt _ hm⟩
      (cosetTrans (rep _) (cosetSymm (reduce k))))
  refine ⟨{ size := m, pos := hm, label := lab, scalar := scalar, onto := ?_,
            same := ?_, plus := ?_ }⟩
  · intro i
    exact ⟨multiple A t i.val, Fin.ext ((scalar i.val).trans (Nat.mod_eq_of_lt i.isLt))⟩
  · intro x y
    constructor
    · intro he
      have h := rep x
      rw [he] at h
      exact cosetTrans (cosetSymm h) (rep y)
    · intro he
      exact unique _ _ (cosetTrans (rep x) (cosetTrans he (cosetSymm (rep y))))
  · intro x y
    let k := (lab x).val + (lab y).val
    have hh : InSameCoset A s (multiple A t k) (A.add x y) := by
      dsimp only [k]
      rw [multipleAdd]
      exact cosetAdd (rep x) (rep y)
    exact congrArg Fin.val (unique (lab (A.add x y)) ⟨k % m, Nat.mod_lt _ hm⟩
      (cosetTrans (rep _) (cosetSymm (cosetTrans (reduce k) hh))))

theorem indexUnique {A : FinAbelianGroup} {s : Vertex A} {m n : Nat}
    (hm : DirectionIndex A s m) (hn : DirectionIndex A s n) : m = n := by
  obtain ⟨p, ps, pe⟩ := hm
  obtain ⟨q, qs, qe⟩ := hn
  let r (i : Fin m) := Classical.choose (ps i)
  have hr (i : Fin m) : p (r i) = i := Classical.choose_spec (ps i)
  apply tbFinSize (fun i => q (r i))
  constructor
  · intro i j h
    exact (hr i).symm.trans (((pe _ _).2 ((qe _ _).1 h)).trans (hr j))
  · intro j
    obtain ⟨x, hx⟩ := qs j
    exact ⟨p x, ((qe _ _).2 ((pe _ _).1 (hr (p x)))).trans hx⟩

theorem CosetChart.index {A : FinAbelianGroup} {s t : Vertex A} (C : CosetChart A s t) :
    DirectionIndex A s C.size := ⟨C.label, C.onto, C.same⟩

theorem CosetChart.atZero {A : FinAbelianGroup} {s t : Vertex A} (C : CosetChart A s t) :
    (C.label A.zero).val = 0 := by simpa only [multiple, Nat.zero_mod] using C.scalar 0

theorem CosetChart.atDir {A : FinAbelianGroup} {s t : Vertex A} (C : CosetChart A s t) :
    (C.label s).val = 0 := by
  have he := (C.same _ _).2 (cosetZero.mpr (directionSelf A s))
  exact (congrArg Fin.val he).symm.trans C.atZero

theorem CosetChart.atGen {A : FinAbelianGroup} {s t : Vertex A} (C : CosetChart A s t) :
    (C.label t).val = 1 % C.size := by simpa [multiple, A.zero_add] using C.scalar 1

theorem threeOrClassical {A : FinAbelianGroup} {S : SixRegCayley A} (P : Triple A S)
    (B : ClassicalInvFreeBaselines) (free : InvFree S) (generate : PairwiseGenerates P) :
    HasThreeHamiltonDecomp A S ∨ ∀ i, DirectionIndex A (P.dir i) 3 := by
  classical
  by_cases ho : A.order % 2 = 1
  · exact Or.inl (B.wlk09 A S free ho)
  by_cases all : ∀ i, DirectionIndex A (P.dir i) 3
  · exact Or.inr all
  apply Or.inl
  have ex : ∃ i, ¬ DirectionIndex A (P.dir i) 3 := Classical.byContradiction
    (fun h => all (fun i => Classical.byContradiction (fun hi => h ⟨i, hi⟩)))
  obtain ⟨i, hi⟩ := ex
  have other : ∀ k : Fin 3, ∃ j : Fin 3, k ≠ j := by decide
  obtain ⟨j, hij⟩ := other i
  obtain ⟨C⟩ := cosetChartExists A (P.dir i) (P.dir j) (pairCovers generate hij)
  have gen : Generator S (P.dir i) := (P.support _).2 ⟨i, Or.inl rfl⟩
  have h3 : C.size ≠ 3 := fun h => hi (h ▸ C.index)
  by_cases h1 : C.size = 1
  · apply B.dean06 A S _ free gen
    intro x
    refine cosetZero.mp ((C.same A.zero x).mp ?_)
    apply Fin.ext
    have hx := (C.label x).isLt
    have hx0 : (C.label x).val < 1 := Nat.lt_of_lt_of_le hx (Nat.le_of_eq h1)
    have hz := C.atZero
    omega
  by_cases h2 : C.size = 2
  · exact B.westlund12 A S _ free gen (h2 ▸ C.index) (generate i)
  have pos := C.pos
  have large : 4 ≤ C.size := by omega
  apply B.westlund14 A S _ C.size free (by omega) gen C.index large
  have outside (k : Fin 3) (hik : i ≠ k) :
      ¬ InDirection A (P.dir i) (A.add (P.dir k) (P.dir k)) := by
    intro hd
    obtain ⟨K⟩ := cosetChartExists A (P.dir i) (P.dir k) (pairCovers generate hik)
    have he := indexUnique K.index C.index
    have hh := (K.same _ _).2 (cosetZero.mpr hd)
    have hv := congrArg Fin.val hh
    have hk1 : 1 < K.size := by omega
    have hk2 : 2 < K.size := by omega
    simp only [K.atZero, K.plus, K.atGen, Nat.mod_eq_of_lt hk1] at hv
    change 0 = 2 % K.size at hv
    rw [Nat.mod_eq_of_lt hk2] at hv
    contradiction
  intro u hu hpos hneg hd
  obtain ⟨k, hk | hk⟩ := (P.support u).1 hu
  · exact outside k (fun e => hpos (hk.trans (congrArg P.dir e.symm))) (hk ▸ hd)
  · apply outside k (fun e => hneg (hk.trans (congrArg (fun a => A.neg (P.dir a)) e.symm)))
    simpa only [hk, A.neg_add, A.neg_neg] using directionNeg hd

def signed {A : FinAbelianGroup} (e : Bool) (x : Vertex A) : Vertex A :=
  if e then A.neg x else x

theorem sameSigned {A : FinAbelianGroup} (e : Bool) (s x y : Vertex A) :
    InSameCoset A (signed (A := A) e s) x y ↔ InSameCoset A s x y := by
  cases e with
  | false => exact Iff.rfl
  | true =>
    have hm : InDirection A (A.neg s) s := by
      have h := directionNeg (directionSelf A (A.neg s))
      rwa [A.neg_neg] at h
    constructor
    · rintro ⟨v, hv, he⟩
      exact ⟨v, directionTrans (directionNeg (directionSelf A s)) hv, he⟩
    · rintro ⟨v, hv, he⟩
      exact ⟨v, directionTrans hm hv, he⟩

def Triple.resign {A : FinAbelianGroup} {S : SixRegCayley A} (P : Triple A S)
    (sign : Fin 3 → Bool) : Triple A S where
  dir := fun i => signed (A := A) (sign i) (P.dir i)
  injective := by
    intro i j he
    cases hi : sign i <;> cases hj : sign j <;>
      simp only [signed, hi, hj, Bool.false_eq_true, ↓reduceIte] at he
    · exact P.injective he
    · exact False.elim (P.opposite i j he)
    · exact False.elim (P.opposite j i he.symm)
    · exact P.injective (by simpa only [A.neg_neg] using congrArg A.neg he)
  opposite := by
    intro i j he
    cases hi : sign i <;> cases hj : sign j <;>
      simp only [signed, hi, hj, Bool.false_eq_true, ↓reduceIte, A.neg_neg] at he
    · exact P.opposite i j he
    · have h := P.injective he
      rw [h, hj] at hi
      contradiction
    · have h := P.injective (by simpa only [A.neg_neg] using congrArg A.neg he)
      rw [h, hj] at hi
      contradiction
    · exact P.opposite j i he.symm
  support := by
    intro v
    rw [P.support]
    constructor <;> rintro ⟨i, h⟩ <;> refine ⟨i, ?_⟩ <;>
      cases hi : sign i <;> simpa [signed, hi, A.neg_neg, or_comm] using h

theorem Triple.free {A : FinAbelianGroup} {S : SixRegCayley A} (P : Triple A S) : InvFree S := by
  intro i hi
  have he := ((A.isInvolution_iff_neg _).1 ⟨S.gens_ne_zero i, hi⟩).2
  obtain ⟨d, h | h⟩ := (P.support _).1 ⟨i, rfl⟩
  · rw [h] at he
    exact P.opposite d d he.symm
  · rw [h, A.neg_neg] at he
    exact P.opposite d d he

structure CharacterThree (A : FinAbelianGroup) where
  val : Vertex A → Fin 3
  zero : val A.zero = 0
  add : ∀ x y, val (A.add x y) = val x + val y

namespace CharacterThree

variable {A : FinAbelianGroup}

def trivial : CharacterThree A where
  val := fun _ => 0
  zero := rfl
  add := fun _ _ => rfl

theorem neg (p : CharacterThree A) (x : Vertex A) : p.val (A.neg x) = -p.val x := by
  have finite : ∀ u v : Fin 3, u + v = 0 → v = -u := by decide
  apply finite
  rw [← p.add, A.add_right_neg, p.zero]

theorem agreeOnDirection (p q : CharacterThree A) {s x : Vertex A}
    (hs : p.val s = q.val s) (hx : InDirection A s x) : p.val x = q.val x := by
  have hm (k : Nat) : p.val (multiple A s k) = q.val (multiple A s k) := by
    induction k with
    | zero => exact p.zero.trans q.zero.symm
    | succ k ih => simp only [multiple, p.add, q.add, ih, hs]
  obtain ⟨a, b, rfl⟩ := hx
  rw [p.add, q.add, p.neg, q.neg, hm, hm]

theorem agreeOnPair (p q : CharacterThree A) (s t : Vertex A)
    (hs : p.val s = q.val s) (ht : p.val t = q.val t) (span : ∀ x, PairSpan A s t x) :
    ∀ x, p.val x = q.val x := by
  intro x
  obtain ⟨a, b, ha, hb, rfl⟩ := span x
  rw [p.add, q.add, p.agreeOnDirection q hs ha, p.agreeOnDirection q ht hb]

def linear (p q : CharacterThree A) (a b : Fin 3) : CharacterThree A where
  val := fun x => a * p.val x + b * q.val x
  zero := by
    rw [p.zero, q.zero]
    exact (by decide : ∀ i j : Fin 3, i * 0 + j * 0 = 0) a b
  add := by
    intro x y
    rw [p.add, q.add]
    exact (by decide : ∀ i j x y z t : Fin 3, i * (x + y) + j * (z + t) =
      (i * x + j * z) + (i * y + j * t)) a b _ _ _ _

def scale (p : CharacterThree A) (k : Fin 3) : CharacterThree A where
  val := fun x => k * p.val x
  zero := by rw [p.zero] <;> exact (by decide : ∀ i : Fin 3, i * 0 = 0) k
  add := by
    intro x y
    rw [p.add]
    exact (by decide : ∀ i x y : Fin 3, i * (x + y) = i * x + i * y) k _ _

theorem chart {s t : Vertex A} (span : ∀ x, PairSpan A s t x)
    (idx : DirectionIndex A s 3) :
    ∃ p : CharacterThree A, p.val s = 0 ∧ p.val t = 1 ∧
      ∀ x y, InSameCoset A s x y ↔ p.val x = p.val y := by
  obtain ⟨C⟩ := cosetChartExists A s t span
  have h : C.size = 3 := indexUnique C.index idx
  let v (x : Vertex A) : Fin 3 :=
    ⟨(C.label x).val, Nat.lt_of_lt_of_le (C.label x).isLt (Nat.le_of_eq h)⟩
  let p : CharacterThree A :=
    { val := v, zero := Fin.ext C.atZero, add := fun x y => Fin.ext (by
        change (C.label (A.add x y)).val = ((C.label x).val + (C.label y).val) % 3
        exact (C.plus x y).trans (congrArg (fun n => ((C.label x).val + (C.label y).val) % n) h)) }
  refine ⟨p, Fin.ext C.atDir, Fin.ext (C.atGen.trans (congrArg (fun n => 1 % n) h)), ?_⟩
  intro x y
  exact (C.same x y).symm.trans ⟨fun e => Fin.ext (congrArg (@Fin.val C.size) e),
    fun e => Fin.ext (congrArg (@Fin.val 3) e)⟩

end CharacterThree

private def packThree (x y : Fin 3) : Fin 9 :=
  ⟨3 * x.val + y.val, by have hx := x.isLt; have hy := y.isLt; omega⟩

private def planeSign (p q : Fin 3) (i : Fin 3) : Bool :=
  if i = 0 then decide (p ≠ 1) else if i = 1 then decide (q ≠ 1) else false

private def basisX (i : Fin 3) : Fin 3 := if i = 1 then 0 else 1
private def basisY (i : Fin 3) : Fin 3 := if i = 0 then 0 else 1

theorem pairwiseHamiltonDecomposition {A : FinAbelianGroup} {S : SixRegCayley A}
    (B : ClassicalInvFreeBaselines) (P : Triple A S) (generate : PairwiseGenerates P) :
    HasThreeHamiltonDecomp A S := by
  rcases threeOrClassical P B P.free generate with solved | idx
  · exact solved
  obtain ⟨X, xb, xa, xl⟩ := CharacterThree.chart
    (pairCovers generate (by decide : (1 : Fin 3) ≠ 0)) (idx 1)
  obtain ⟨Y, ya, yb, yl⟩ := CharacterThree.chart
    (pairCovers generate (by decide : (0 : Fin 3) ≠ 1)) (idx 0)
  obtain ⟨Z, zc, za, zl⟩ := CharacterThree.chart
    (pairCovers generate (by decide : (2 : Fin 3) ≠ 0)) (idx 2)
  let p := X.val (P.dir 2)
  let q := Y.val (P.dir 2)
  let t := Z.val (P.dir 1)
  have hp : p ≠ 0 := by
    intro h
    have he := X.agreeOnPair CharacterThree.trivial (P.dir 1) (P.dir 2)
      xb h (pairCovers generate (by decide : (1 : Fin 3) ≠ 2)) (P.dir 0)
    exact (by decide : (1 : Fin 3) ≠ 0) (xa.symm.trans he)
  have hq : q ≠ 0 := by
    intro h
    have he := Y.agreeOnPair CharacterThree.trivial (P.dir 0) (P.dir 2)
      ya h (pairCovers generate (by decide : (0 : Fin 3) ≠ 2)) (P.dir 1)
    exact (by decide : (1 : Fin 3) ≠ 0) (yb.symm.trans he)
  have formula (x : Vertex A) : Z.val x = 1 * X.val x + t * Y.val x := by
    refine Z.agreeOnPair (X.linear Y 1 t) (P.dir 0) (P.dir 1) ?_ ?_
      (pairCovers generate (by decide : (0 : Fin 3) ≠ 1)) x
    · change Z.val (P.dir 0) = 1 * X.val (P.dir 0) + t * Y.val (P.dir 0)
      rw [za, xa, ya]
      exact (by decide : ∀ v : Fin 3, 1 = 1 * 1 + v * 0) t
    · change t = 1 * X.val (P.dir 1) + t * Y.val (P.dir 1)
      rw [xb, yb]
      exact (by decide : ∀ v : Fin 3, v = 1 * 0 + v * 1) t
  have relation : 1 * p + t * q = 0 := (formula (P.dir 2)).symm.trans zc
  let Q := P.resign (planeSign p q)
  let U := X.scale p
  let V := Y.scale q
  let pi (z : Vertex A) := packThree (U.val z) (V.val z)
  have scalars : ∀ k : Fin 3, k ≠ 0 →
      k * (if k ≠ 1 then -(1 : Fin 3) else 1) = 1 ∧ k * k = 1 := by decide
  have mul0 : ∀ k : Fin 3, k * 0 = 0 := by decide
  have neg0 : -(0 : Fin 3) = 0 := rfl
  have images (d : Fin 3) :
      U.val (Q.dir d) = basisX d ∧ V.val (Q.dir d) = basisY d := by
    rcases finThree d with rfl | rfl | rfl
    · by_cases e : p = 1
      · simp [Q, Triple.resign, planeSign, signed, U, V, CharacterThree.scale,
          basisX, basisY, e, xa, ya, mul0]
      · have h₁ := (scalars p hp).1
        simp only [ite_eq_left e] at h₁
        simp [Q, Triple.resign, planeSign, signed, U, V, CharacterThree.scale,
          basisX, basisY, e, X.neg, Y.neg, xa, ya, h₁, neg0, mul0]
    · by_cases e : q = 1
      · simp [Q, Triple.resign, planeSign, signed, U, V, CharacterThree.scale,
          basisX, basisY, e, xb, yb, mul0]
      · have h₁ := (scalars q hq).1
        simp only [ite_eq_left e] at h₁
        simp [Q, Triple.resign, planeSign, signed, U, V, CharacterThree.scale,
          basisX, basisY, e, X.neg, Y.neg, xb, yb, h₁, neg0, mul0]
    · change p * p = 1 ∧ q * q = 1
      exact ⟨(scalars p hp).2, (scalars q hq).2⟩
  have transit : ∀ d x y : Fin 3, packThree (x + basisX d) (y + basisY d) =
      planeStep d (packThree x y) := by decide
  have move (d : Fin 3) (x : Vertex A) :
      pi (A.add x (Q.dir d)) = planeStep d (pi x) := by
    dsimp only [pi]
    rw [U.add, V.add, (images d).1, (images d).2]
    exact transit d _ _
  have onto : ∀ v : Fin 9, ∃ z, pi z = v := by
    have base : ∃ z, pi z = (0 : Fin 9) :=
      ⟨A.zero, by
        change packThree (U.val A.zero) (V.val A.zero) = 0
        rw [U.zero, V.zero] <;> rfl⟩
    have advance (d : Fin 3) {v : Fin 9} (h : ∃ z, pi z = v) :
        ∃ z, pi z = planeStep d v := by
      obtain ⟨z, rfl⟩ := h
      exact ⟨_, move d z⟩
    have a : ∃ z, pi z = (3 : Fin 9) := advance 0 base
    have b : ∃ z, pi z = (6 : Fin 9) := advance 0 a
    have c : ∃ z, pi z = (1 : Fin 9) := advance 1 base
    have d : ∃ z, pi z = (4 : Fin 9) := advance 1 a
    have e : ∃ z, pi z = (7 : Fin 9) := advance 1 b
    have f : ∃ z, pi z = (2 : Fin 9) := advance 1 c
    have g : ∃ z, pi z = (5 : Fin 9) := advance 1 d
    have k : ∃ z, pi z = (8 : Fin 9) := advance 1 e
    intro j
    have eq : ∀ i : Fin 9, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
        i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by decide
    rcases eq j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  apply threeSquareLift Q pi onto move
  intro i x y
  change InSameCoset A (signed (A := A) (planeSign p q i) (P.dir i)) x y ↔ _
  rw [sameSigned]
  have rows :
      ∀ p q t : Fin 3, p ≠ 0 → q ≠ 0 → 1 * p + t * q = 0 →
        ∀ x y u v : Fin 3,
          let a := packThree (p * x) (q * y)
          let b := packThree (p * u) (q * v)
          (y = v ↔ planeLabel 0 a = planeLabel 0 b) ∧
          (x = u ↔ planeLabel 1 a = planeLabel 1 b) ∧
          (1 * x + t * y = 1 * u + t * v ↔ planeLabel 2 a = planeLabel 2 b) := by decide
  have r := rows p q t hp hq relation (X.val x) (Y.val x) (X.val y) (Y.val y)
  rcases finThree i with rfl | rfl | rfl
  · exact (yl x y).trans r.1
  · exact (xl x y).trans r.2.1
  · rw [zl, formula x, formula y]
    exact r.2.2

theorem smallCyclicComplement {A : FinAbelianGroup} (S : SixRegCayley A)
    (B : ClassicalInvFreeBaselines) (c s : Vertex A) (hc : Generator S c)
    (regular : A.add c c ≠ A.zero) {m : Nat} (hm : 0 < m) (bound : m ≤ 16)
    (period : multiple A s m = A.zero)
    (inside : ∀ i, S.gens i ≠ c → S.gens i ≠ A.neg c → InDirection A s (S.gens i)) :
    HasThreeHamiltonDecomp A S := by
  apply B.smallQuarticFibre A S c hc regular
  refine ⟨fun i => multiple A s i.val, ?_⟩
  intro v hv
  have contained : InDirection A s v := by
    induction hv with
    | zero => exact directionZero A s
    | step i _ hp hn ih => exact directionAdd ih (inside i hp hn)
  obtain ⟨i, hi⟩ := (directionRepresentatives hm period v).mp contained
  exact ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt bound⟩, hi.symm⟩

theorem smallThreeByThreeComplement {A : FinAbelianGroup} (S : SixRegCayley A)
    (B : ClassicalInvFreeBaselines) (a b c : Vertex A) (ha : Generator S a)
    (regular : A.add a a ≠ A.zero) (hb : multiple A b 3 = A.zero) (hc : multiple A c 3 = A.zero)
    (gens : ∀ i, S.gens i ≠ a → S.gens i ≠ A.neg a → PairSpan A b c (S.gens i)) :
    HasThreeHamiltonDecomp A S := by
  apply B.smallQuarticFibre A S a ha regular
  refine ⟨fun t => A.add (multiple A b (t.val / 3)) (multiple A c (t.val % 3)), ?_⟩
  intro v hv
  have contained : PairSpan A b c v := by
    induction hv with
    | zero => exact ⟨A.zero, A.zero, directionZero A b, directionZero A c, (A.zero_add _).symm⟩
    | step i _ hp hn ih => exact pairSpanAdd ih (gens i hp hn)
  obtain ⟨y, z, hy, hz, he⟩ := contained
  obtain ⟨i, hi⟩ := (directionRepresentatives (by decide : 0 < 3) hb y).mp hy
  obtain ⟨j, hj⟩ := (directionRepresentatives (by decide : 0 < 3) hc z).mp hz
  have bi := i.isLt
  have bj := j.isLt
  refine ⟨⟨3 * i.val + j.val, by omega⟩, ?_⟩
  change A.add (multiple A b ((3 * i.val + j.val) / 3))
    (multiple A c ((3 * i.val + j.val) % 3)) = v
  rw [show (3 * i.val + j.val) / 3 = i.val by omega,
    show (3 * i.val + j.val) % 3 = j.val by omega, ← hi, ← hj, ← he]

theorem divideDoubledIndex {d n u : Nat} (hd : d ∣ n) :
    d ∣ 2 * u ↔ d ∣ 2 * Nat.gcd n u := by
  constructor
  · intro h
    have hdn := Nat.dvd_trans hd (Nat.dvd_mul_left n 2)
    have hboth := Nat.dvd_gcd hdn h
    simpa only [Nat.gcd_mul_left] using hboth
  · intro h
    exact Nat.dvd_trans h (Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_right n u))

theorem largeDivisorOfDouble {x y : Nat} (hx : 0 < x) (hxy : x ≤ y) (hd : y ∣ 2 * x) :
    y = x ∨ y = 2 * x := by
  obtain ⟨k, hk⟩ := hd
  have hk2 : k ≤ 2 := by
    apply Classical.byContradiction
    intro hn
    have hh := Nat.mul_le_mul_left y (show 3 ≤ k by omega)
    rw [← hk] at hh
    omega
  have hkpos : k ≠ 0 := by
    intro he
    rw [he, Nat.mul_zero] at hk
    omega
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · simp only [Nat.mul_one] at hk
    exact Or.inr hk.symm
  · exact Or.inl (by omega)

theorem gcdTwoIndices {b c : Nat} (hb : 0 < b) (ho : b ≤ c)
    (hn : 1 < Nat.gcd b c) (hodd : ¬ 2 ∣ Nat.gcd b c)
    (blocked : 4 ≤ c → c ∣ 4 ∨ c ∣ 2 * b) :
    3 ≤ b ∧ b % 2 = 1 ∧ (c = b ∨ c = 2 * b) := by
  let g := Nat.gcd b c
  have hg : 3 ≤ g := by
    have hn2 : g ≠ 2 := fun he => hodd (show 2 ∣ g by rw [he] <;> decide)
    change 1 < g at hn
    omega
  have hgb : g ≤ b := Nat.gcd_le_left c hb
  have hno : ¬ c ∣ 4 := by
    intro h
    have hd : g ∣ 4 := Nat.dvd_trans (Nat.gcd_dvd_right b c) h
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
    rcases (show g = 3 ∨ g = 4 by omega) with h3 | h4
    · rw [h3] at hd
      exact (by decide : ¬ 3 ∣ 4) hd
    · apply hodd
      change 2 ∣ g
      rw [h4] <;> decide
  have pair : c = b ∨ c = 2 * b := by
    by_cases h4 : 4 ≤ c
    · exact largeDivisorOfDouble hb ho ((blocked h4).resolve_left hno)
    · exact Or.inl (by omega)
  have hdiv : b ∣ c := by
    rcases pair with he | he
    · simpa only [he] using Nat.dvd_refl b
    · simpa only [he] using Nat.dvd_mul_left b 2
  have hgval := Nat.gcd_eq_left hdiv
  rw [hgval] at hodd
  have hrem : b % 2 ≠ 0 := fun h => hodd (Nat.dvd_of_mod_eq_zero h)
  exact ⟨by omega, by omega, pair⟩

theorem gcdThreeIndices {b c : Nat} (hb : 3 ≤ b) (ho : b ≤ c)
    (connected : ¬ (3 ∣ b ∧ 3 ∣ c))
    (badB : 4 ≤ b → b ∣ 6 ∨ b ∣ 2 * c) (badC : 4 ≤ c → c ∣ 6 ∨ c ∣ 2 * b) :
    (4 ≤ b ∧ (¬ 3 ∣ b) ∧ (c = b ∨ c = 2 * b)) ∨ (b = 4 ∧ c = 6) := by
  have h4 : 4 ≤ c := by
    apply Classical.byContradiction
    intro hn
    have hb3 : b = 3 := by omega
    have hc3 : c = 3 := by omega
    exact connected ⟨by rw [hb3] <;> decide, by rw [hc3] <;> decide⟩
  rcases badC h4 with h6 | h2
  · have hle := Nat.le_of_dvd (by decide : 0 < 6) h6
    have hc6 : c = 6 := by
      rcases (show c = 4 ∨ c = 5 ∨ c = 6 by omega) with e | e | e
      · rw [e] at h6
        exact False.elim ((by decide : ¬ 4 ∣ 6) h6)
      · rw [e] at h6
        exact False.elim ((by decide : ¬ 5 ∣ 6) h6)
      · exact e
    subst c
    have h3 : ¬ 3 ∣ b := fun h => connected ⟨h, by decide⟩
    rcases (show b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 by omega) with e | e | e | e
    · subst b
      exact False.elim (h3 (by decide))
    · exact Or.inr ⟨e, rfl⟩
    · subst b
      rcases badB (by decide) with h | h
      · exact False.elim ((by decide : ¬ 5 ∣ 6) h)
      · exact False.elim ((by decide : ¬ 5 ∣ 2 * 6) h)
    · subst b
      exact False.elim (h3 (by decide))
  · have pair := largeDivisorOfDouble (by omega : 0 < b) ho h2
    have hnot : ¬ 3 ∣ b := by
      intro h
      apply connected
      refine ⟨h, ?_⟩
      rcases pair with e | e
      · simpa only [e] using h
      · rw [e]
        exact Nat.dvd_trans h (Nat.dvd_mul_left b 2)
    have hb3 : b ≠ 3 := fun e => hnot (show 3 ∣ b by rw [e] <;> decide)
    exact Or.inl ⟨by omega, hnot, pair⟩

theorem largeIndexPattern {x y z : Nat} (h4 : 4 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (connected : Nat.gcd (Nat.gcd x y) z = 1)
    (hx : x ∣ 2 * y ∨ x ∣ 2 * z) (hy : y ∣ 2 * x ∨ y ∣ 2 * z)
    (hz : z ∣ 2 * x ∨ z ∣ 2 * y) :
    x = 4 ∧ 5 ≤ y ∧ y % 2 = 1 ∧ z = 2 * y := by
  have choices : z = x ∨ z = 2 * x ∨ z = y ∨ z = 2 * y := by
    rcases hz with hz | hz
    · rcases largeDivisorOfDouble (by omega : 0 < x) (by omega : x ≤ z) hz with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (largeDivisorOfDouble (by omega : 0 < y) hyz hz))
  have cop : Nat.Coprime x y := by
    have hd : Nat.gcd x y ∣ z := by
      rcases choices with e | e | e | e
      · simpa only [e] using Nat.gcd_dvd_left x y
      · rw [e]
        exact Nat.dvd_trans (Nat.gcd_dvd_left x y) (Nat.dvd_mul_left x 2)
      · simpa only [e] using Nat.gcd_dvd_right x y
      · rw [e]
        exact Nat.dvd_trans (Nat.gcd_dvd_right x y) (Nat.dvd_mul_left y 2)
    exact (Nat.gcd_eq_left hd).symm.trans connected
  have hne : x ≠ y := by
    intro h
    have hc := cop.gcd_eq_one
    rw [h, Nat.gcd_self] at hc
    omega
  rcases choices with e | e | e | e
  · omega
  · have hd : y ∣ 4 := by
      rcases hy with h | h
      · exact Nat.dvd_trans (cop.symm.dvd_of_dvd_mul_right h) (by decide : 2 ∣ 4)
      · rw [e, ← Nat.mul_assoc] at h
        exact cop.symm.dvd_of_dvd_mul_right h
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
    omega
  · rw [e] at hx
    have hd := cop.dvd_of_dvd_mul_right (hx.elim id id)
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  · have hd : x ∣ 4 := by
      rcases hx with h | h
      · exact Nat.dvd_trans (cop.dvd_of_dvd_mul_right h) (by decide : 2 ∣ 4)
      · rw [e, ← Nat.mul_assoc] at h
        exact cop.dvd_of_dvd_mul_right h
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
    have he : x = 4 := by omega
    have hodd : y % 2 ≠ 0 := by
      intro h
      have h2 : 2 ∣ x := by rw [he] <;> decide
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) h2
        (Nat.dvd_of_mod_eq_zero h) cop
    exact ⟨he, by omega, by omega, e⟩

def threeSheetCut (h i : Nat) : Nat :=
  if i % 2 = 0 then i else h + i

theorem threeSheetResidue {h i : Nat} (hi : i + 1 < h) : threeSheetCut h i % h = i := by
  have ht : i < h := by omega
  unfold threeSheetCut
  split
  · exact Nat.mod_eq_of_lt ht
  · rw [Nat.add_mod_left, Nat.mod_eq_of_lt ht]

theorem threeSheetGaps {h q i j : Nat}
    (hi : i + 1 < h) (hj : j + 1 < h) (hq : 2 * h ≤ q) :
    threeSheetCut h i + 1 < q ∧ threeSheetCut h i + 1 ≠ threeSheetCut h j := by
  by_cases ei : i % 2 = 0 <;> by_cases ej : j % 2 = 0 <;>
    simp only [threeSheetCut, ei, ej, ↓reduceIte] <;> omega

theorem modInTwoPeriods {x h : Nat} (hh : x < 2 * h) :
    x % h = if x < h then x else x - h := by
  by_cases hlt : x < h
  · simp only [ite_eq_left hlt, Nat.mod_eq_of_lt hlt]
  · rw [ite_eq_right hlt, Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt)]
    exact Nat.mod_eq_of_lt (by omega)

theorem fourSheetStarters {h : Nat} (hmin : 5 ≤ h) (odd : h % 2 = 1) (r : Nat) (hr : r < h) :
    (∃ i, i + 1 < h ∧ (2 * i) % h = r) ↔ r ≠ h - 2 := by
  constructor
  · rintro ⟨i, hi, he⟩
    rw [modInTwoPeriods (by omega : 2 * i < 2 * h)] at he
    split at he <;> omega
  · intro hne
    by_cases even : r % 2 = 0
    · refine ⟨r / 2, by omega, ?_⟩
      rw [show 2 * (r / 2) = r by omega, Nat.mod_eq_of_lt hr]
    · refine ⟨(r + h) / 2, by omega, ?_⟩
      rw [show 2 * ((r + h) / 2) = r + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

theorem fourSheetGap {k g delta : Nat} (hk : k % 2 = 0) (hg : g % 2 = 0)
    (hd : delta % 4 = 2) (space : delta < g)
    (ends : ¬ (k % 4 = 2 ∧ (k + g) % 4 = 2)) :
    ∃ z, k < z - delta ∧ z - delta ≤ z ∧ z < k + g ∧
      (z % 4 = 2 ∨ z % 4 = 3) ∧ z % 4 ≠ 1 ∧ (z + 1) % 4 ≠ 1 := by
  by_cases room : delta + 4 ≤ g
  · by_cases h1 : (k + delta + 1) % 4 = 2 ∨ (k + delta + 1) % 4 = 3
    · exact ⟨k + delta + 1, by omega⟩
    · by_cases h2 : (k + delta + 2) % 4 = 2 ∨ (k + delta + 2) % 4 = 3
      · exact ⟨k + delta + 2, by omega⟩
      · exact ⟨k + delta + 3, by omega⟩
  · have he : g = delta + 2 := by omega
    exact ⟨k + g - 1, by omega⟩

/-- Coordinates are unwrapped across the end of the cyclic interval. -/
theorem fourSheetOrigin {L k l delta : Nat} (_length : 8 ≤ L) (four : 4 ∣ L)
    (kl : k < l) (bound : l < L) (ek : k % 2 = 0) (el : l % 2 = 0)
    (different : ¬ (k % 4 = 2 ∧ l % 4 = 2))
    (hd : delta % 4 = 2) (short : delta < L / 2) :
    ∃ z, ((k < z - delta ∧ z < l) ∨ (l < z - delta ∧ z < k + L)) ∧
      (z % 4 = 2 ∨ z % 4 = 3) ∧ (z + 1) % 4 ≠ 1 := by
  obtain ⟨m, hm⟩ := four
  by_cases h : L / 2 ≤ l - k
  · have finish : k + (l - k) = l := by omega
    have good : ¬ (k % 4 = 2 ∧ (k + (l - k)) % 4 = 2) := by simpa only [finish] using different
    obtain ⟨z, low, _, high, sheet, _, side⟩ := fourSheetGap (k := k) (g := l - k) ek
      (by omega) hd (by omega) good
    exact ⟨z, Or.inl ⟨low, by omega⟩, sheet, side⟩
  · have good : ¬ (l % 4 = 2 ∧ (l + (k + L - l)) % 4 = 2) := by omega
    obtain ⟨z, low, _, high, sheet, _, side⟩ :=
      fourSheetGap (k := l) (g := k + L - l) el (by omega) hd (by omega) good
    exact ⟨z, Or.inr ⟨low, by omega⟩, sheet, side⟩

def iterate {V : Type} (f : V → V) (x : V) : Nat → V
  | 0 => x
  | k + 1 => f (iterate f x k)

theorem iterateStart {V : Type} (f : V → V) (x : V) (k : Nat) :
    iterate f (f x) k = f (iterate f x k) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

theorem iterateUndo {V : Type} (f g : V → V) (inv : ∀ x, g (f x) = x) (x : V) (k : Nat) :
    iterate g (iterate f x k) k = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change g (iterate g (f (iterate f x k)) k) = x
    rw [← iterateStart g, inv, ih]

theorem twoSheetReturn {V : Type} (P Pback Qback : V → V)
    (left : ∀ x, Pback (P x) = x) (right : ∀ x, P (Pback x) = x)
    (second : ∀ x, Qback (P (P x)) = x)
    (cycle : ∀ x y, ∃ k, iterate P x k = y) :
    (∀ x, Qback (P x) = Pback x) ∧
    ∀ x y, ∃ k, iterate (fun z => Qback (P z)) x k = y := by
  have returnMap (x : V) : Qback (P x) = Pback x := by
    have h := second (Pback x)
    rwa [right] at h
  refine ⟨returnMap, ?_⟩
  intro x y
  obtain ⟨k, hk⟩ := cycle y x
  refine ⟨k, ?_⟩
  rw [show (fun z => Qback (P z)) = Pback from funext returnMap, ← hk]
  exact iterateUndo P Pback left y k

structure AddMap (A B : FinAbelianGroup) where
  toFun : Vertex A → Vertex B
  add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

namespace AddMap

variable {A B : FinAbelianGroup}

theorem zero (f : AddMap A B) : f.toFun A.zero = B.zero := by
  apply B.add_left_cancel (x := f.toFun A.zero)
  rw [← f.add, A.zero_add, B.add_zero]

theorem neg (f : AddMap A B) (x : Vertex A) : f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply B.add_left_cancel (x := f.toFun x)
  rw [← f.add, A.add_right_neg, f.zero, B.add_right_neg]

theorem mapMultiple (f : AddMap A B) (s : Vertex A) (n : Nat) :
    f.toFun (multiple A s n) = multiple B (f.toFun s) n := by
  induction n with
  | zero => exact f.zero
  | succ k ih => simp only [multiple, f.add, ih]

theorem mapDirection (f : AddMap A B) {s x : Vertex A}
    (h : InDirection A s x) : InDirection B (f.toFun s) (f.toFun x) := by
  obtain ⟨p, q, rfl⟩ := h
  exact ⟨p, q, by rw [f.add, f.neg, f.mapMultiple, f.mapMultiple]⟩

end AddMap

theorem oddDoubleInDirection {B : FinAbelianGroup} {s u : Vertex B}
    (odd : ∃ k : Nat, multiple B u (2 * k + 1) = B.zero)
    (hd : InDirection B s (B.add u u)) : InDirection B s u := by
  obtain ⟨k, hk⟩ := odd
  let z := multiple B (B.add u u) k
  have htwo : multiple B u 2 = B.add u u := by simp [multiple, B.zero_add]
  have hz : B.add z u = B.zero := by
    change B.add (multiple B (B.add u u) k) u = B.zero
    rw [← htwo, multipleMul]
    exact hk
  have hu : u = B.neg z := B.add_left_cancel (hz.trans (B.add_right_neg z).symm)
  exact hu.symm ▸ directionNeg (directionMultiple hd k)

theorem threeContainments (R : Fin 3 → Fin 3 → Prop) (refl : ∀ i, R i i)
    (trans : ∀ {i j k}, R i j → R j k → R i k)
    (incoming : ∀ i, ∃ j, j ≠ i ∧ R j i) : ∃ i, ∀ j, R j i := by
  have h0 : R 1 0 ∨ R 2 0 := by
    obtain ⟨j, hj, h⟩ := incoming 0
    rcases finThree j with e | e | e
    · exact False.elim (hj e)
    · exact Or.inl (e ▸ h)
    · exact Or.inr (e ▸ h)
  have h1 : R 0 1 ∨ R 2 1 := by
    obtain ⟨j, hj, h⟩ := incoming 1
    rcases finThree j with e | e | e
    · exact Or.inl (e ▸ h)
    · exact False.elim (hj e)
    · exact Or.inr (e ▸ h)
  have h2 : R 0 2 ∨ R 1 2 := by
    obtain ⟨j, hj, h⟩ := incoming 2
    rcases finThree j with e | e | e
    · exact Or.inl (e ▸ h)
    · exact Or.inr (e ▸ h)
    · exact False.elim (hj e)
  have top (i : Fin 3) (a : R 0 i) (b : R 1 i) (c : R 2 i) : ∃ k, ∀ j, R j k := by
    refine ⟨i, ?_⟩
    intro j
    rcases finThree j with rfl | rfl | rfl <;> assumption
  rcases h0 with a | a
  · rcases h1 with b | b
    · rcases h2 with c | c
      · exact top 2 c (trans a c) (refl 2)
      · exact top 2 (trans b c) c (refl 2)
    · exact top 0 (refl 0) a (trans b a)
  · rcases h2 with c | c
    · rcases h1 with b | b
      · exact top 1 b (refl 1) (trans a b)
      · exact top 1 (trans c b) (refl 1) b
    · exact top 0 (refl 0) (trans c a) a

theorem generatedClosure {A : FinAbelianGroup} (S : SixRegCayley A) (M : Vertex A → Prop)
    (hz : M A.zero) (hs : ∀ x i, M x → M (A.add x (S.gens i))) : ∀ x, M x := by
  have along {a b : Vertex A} (h : CayleyReach A S.gens a b) : M a → M b := by
    induction h with
    | refl => exact id
    | step _ edge ih =>
      obtain ⟨i, rfl⟩ := edge
      exact fun ha => hs _ i (ih ha)
  exact fun x => along (S.connected A.zero x) hz

/-- The odd Hall projection is one instance of this result about odd torsion images. -/
theorem oddHallDirection {A B : FinAbelianGroup} {S : SixRegCayley A} (P : Triple A S)
    (f : AddMap A B) (surj : ∀ y, ∃ x, f.toFun x = y)
    (odd : ∀ y, ∃ k : Nat, multiple B y (2 * k + 1) = B.zero)
    (noncyclic : ¬ ∃ s, ∀ x, InDirection B s x) :
    ∃ i, ∀ j, j ≠ i → ¬ InDirection A (P.dir i) (A.add (P.dir j) (P.dir j)) := by
  classical
  apply Classical.byContradiction
  intro hn
  let R (j i : Fin 3) := InDirection B (f.toFun (P.dir i)) (f.toFun (P.dir j))
  have incoming (i : Fin 3) : ∃ j, j ≠ i ∧ R j i := by
    apply Classical.byContradiction
    intro h
    apply hn
    refine ⟨i, ?_⟩
    intro j hji hd
    have hm := f.mapDirection hd
    rw [f.add] at hm
    exact h ⟨j, hji, oddDoubleInDirection (odd _) hm⟩
  obtain ⟨i, hi⟩ := threeContainments R (fun j => directionSelf B _)
    (fun a b => directionTrans b a) incoming
  let s := f.toFun (P.dir i)
  have all (x : Vertex A) : InDirection B s (f.toFun x) := by
    refine generatedClosure S (fun z => InDirection B s (f.toFun z)) ?_ ?_ x
    · rw [f.zero]
      exact directionZero B s
    · intro z k hz
      rw [f.add]
      apply directionAdd hz
      obtain ⟨j, h | h⟩ := (P.support (S.gens k)).1 ⟨k, rfl⟩
      · rw [h]
        exact hi j
      · rw [h, f.neg]
        exact directionNeg (hi j)
  apply noncyclic
  refine ⟨s, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := surj y
  exact all x

private def sixMap (a b c d e f i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

theorem fixedPartner (p : Fin 6 → Fin 6) (hp : ∀ i, p (p i) = i)
    (i : Fin 6) (hi : p i = i) : ∃ j, j ≠ i ∧ p j = j := by
  classical
  apply Classical.byContradiction
  intro hno
  have hne : ∀ j : Fin 6, j ≠ i → p j ≠ j := fun j hj he => hno ⟨j, hj, he⟩
  have hinj : Function.Injective p := fun x y h => by rw [← hp x, ← hp y, h]
  have h1 : ∀ u : Fin 6, ∃ a : Fin 6, a ≠ u := by decide
  obtain ⟨a, hai⟩ := h1 i
  have hpai : p a ≠ i := fun h => hai (hinj (h.trans hi.symm))
  have hpaa : p a ≠ a := hne a hai
  have h3 : ∀ u v w : Fin 6, ∃ b : Fin 6, b ≠ u ∧ b ≠ v ∧ b ≠ w := by decide
  obtain ⟨b, hbi, hba, hbpa⟩ := h3 i a (p a)
  have hpbi : p b ≠ i := fun h => hbi (hinj (h.trans hi.symm))
  have hpba : p b ≠ a := fun h => hbpa (hinj (by rw [h, hp a]))
  have hpbpa : p b ≠ p a := fun h => hba (hinj h)
  have hpbb : p b ≠ b := hne b hbi
  have h5 : ∀ u1 u2 u3 u4 u5 : Fin 6,
      ∃ c : Fin 6, c ≠ u1 ∧ c ≠ u2 ∧ c ≠ u3 ∧ c ≠ u4 ∧ c ≠ u5 := by
    intro u1 u2 u3 u4 u5
    apply Classical.byContradiction
    intro hno
    have hsub : List.finRange 6 ⊆ [u1, u2, u3, u4, u5] := fun c _ => by
      have hmem : c = u1 ∨ c = u2 ∨ c = u3 ∨ c = u4 ∨ c = u5 :=
        Classical.byContradiction fun hn => hno ⟨c,
          fun h => hn (Or.inl h), fun h => hn (Or.inr (Or.inl h)),
          fun h => hn (Or.inr (Or.inr (Or.inl h))),
          fun h => hn (Or.inr (Or.inr (Or.inr (Or.inl h)))),
          fun h => hn (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
      simpa using hmem
    have hle := (List.nodup_finRange 6).length_le_of_subset hsub
    simp at hle
  obtain ⟨c, hci, hca, hcpa, hcb, hcpb⟩ := h5 i a (p a) b (p b)
  have hpci : p c ≠ i := fun h => hci (hinj (h.trans hi.symm))
  have hpca : p c ≠ a := fun h => hcpa (hinj (by rw [h, hp a]))
  have hpcpa : p c ≠ p a := fun h => hca (hinj h)
  have hpcb : p c ≠ b := fun h => hcpb (hinj (by rw [h, hp b]))
  have hpcpb : p c ≠ p b := fun h => hcb (hinj h)
  have hpcc : p c ≠ c := hne c hci
  have nd7 : ([i, a, p a, b, p b, c, p c] : List (Fin 6)).Nodup := by
    simp [List.nodup_cons, Ne.symm hai, Ne.symm hpai, Ne.symm hbi, Ne.symm hpbi, Ne.symm hci, Ne.symm hpci,
          Ne.symm hpaa, Ne.symm hba, Ne.symm hpba, Ne.symm hca, Ne.symm hpca,
          Ne.symm hbpa, Ne.symm hpbpa, Ne.symm hcpa, Ne.symm hpcpa,
          Ne.symm hpbb, Ne.symm hcb, Ne.symm hpcb, Ne.symm hcpb, Ne.symm hpcpb, Ne.symm hpcc]
  have hsub : [i, a, p a, b, p b, c, p c] ⊆ List.finRange 6 := fun _ _ => List.mem_finRange _
  have hle := nd7.length_le_of_subset hsub
  simp at hle

theorem invFreeOfUniqueInvolution {A : FinAbelianGroup} (S : SixRegCayley A)
    (unique : ∀ x y, A.IsInvolution x → A.IsInvolution y → x = y) : InvFree S := by
  let p (i : Fin 6) := Classical.choose (S.gens_neg_closed i)
  have rev (i : Fin 6) : A.neg (S.gens i) = S.gens (p i) :=
    Classical.choose_spec (S.gens_neg_closed i)
  have invol (i : Fin 6) : p (p i) = i := by
    apply S.gens_inj
    rw [← rev (p i), ← rev i, A.neg_neg]
  intro i h
  have hi : A.IsInvolution (S.gens i) := ⟨S.gens_ne_zero i, h⟩
  have hp : p i = i :=
    S.gens_inj ((rev i).symm.trans ((A.isInvolution_iff_neg _).mp hi).2)
  obtain ⟨j, hji, hj⟩ := fixedPartner p invol i hp
  have hjinv : A.IsInvolution (S.gens j) := (A.isInvolution_iff_neg _).mpr
    ⟨S.gens_ne_zero j, (rev j).trans (congrArg S.gens hj)⟩
  exact hji (S.gens_inj (unique _ _ hjinv hi))

end SectionFour
end AlspachSixReg
