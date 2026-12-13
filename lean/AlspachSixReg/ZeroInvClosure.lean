import AlspachSixReg.SpecGate
import AlspachSixReg.TwistedBundle
import AlspachSixReg.NoncyclicZeroInv

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Partial module. The case-specific proofs that all three switched factors are
connected remain incomplete, so this source does not export
`theorem_zero_involutions`. The new source has not been elaborated.

There is a bounds issue when applying `OddLayer.placements_exhaustive` to
physical vertices. For r = 10, the unrestricted placement predicate accepts
Y 11 and X 3 as opposite, although Y 11 represents Y 1, on the same side
as X 3. `BoundedPlacement.placements` supplies bounded witnesses for every
offset, including the reversed endpoint.
-/

namespace AlspachSixReg
namespace ZeroInv
namespace Closure

private theorem leastIndex {P : Nat → Prop} {k : Nat} (hk : P k) :
    ∃ m, P m ∧ ∀ j, j < m → ¬ P j := by
  classical
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j, j < k ∧ P j
    · obtain ⟨j, hj, hp⟩ := h
      exact ih j hj hp
    · exact ⟨k, hk, fun j hj hp => h ⟨j, hj, hp⟩⟩

private theorem finBound {a b : Nat} (f : Fin a → Fin b) (hf : Function.Injective f) :
    a ≤ b := by
  have nd : ((List.finRange a).map f).Nodup :=
    List.Pairwise.map f (fun _ _ h e => h (hf e)) (List.nodup_finRange a)
  have sub : (List.finRange a).map f ⊆ List.finRange b := fun x _ => List.mem_finRange x
  simpa only [List.length_map, List.length_finRange] using nd.length_le_of_subset sub

private theorem firstRepeat {n : Nat} (v : Nat → Fin n) :
    ∃ m, (∃ i, i < m ∧ v i = v m) ∧
      ∀ i j, i < m → j < m → v i = v j → i = j := by
  classical
  have someRepeat : ∃ j i, i < j ∧ v i = v j := by
    apply Classical.byContradiction
    intro noneFound
    have inj : Function.Injective (fun i : Fin (n + 1) => v i.val) := by
      intro i j h
      apply Fin.ext
      by_cases lt : i.val < j.val
      · exact False.elim (noneFound ⟨j.val, i.val, lt, h⟩)
      by_cases gt : j.val < i.val
      · exact False.elim (noneFound ⟨i.val, j.val, gt, h.symm⟩)
      omega
    have bad := finBound _ inj
    omega
  obtain ⟨j, hj⟩ := someRepeat
  obtain ⟨m, hm, before⟩ := leastIndex (P := fun k => ∃ i, i < k ∧ v i = v k) hj
  refine ⟨m, hm, ?_⟩
  intro i k hi hk e
  by_cases lt : i < k
  · exact False.elim (before k hk ⟨i, lt, e⟩)
  by_cases gt : k < i
  · exact False.elim (before i hi ⟨k, gt, e.symm⟩)
  omega

private def advance {V : Type} (f : V → V) (x : V) : Nat → V
  | 0 => x
  | k + 1 => f (advance f x k)

private theorem nextVal {m : Nat} (hm : 0 < m) (i : Fin m) :
    (cycNext hm i).val = if i.val + 1 < m then i.val + 1 else 0 := by
  have hi := i.isLt
  change (i.val + 1) % m = _
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.val + 1 = m by omega, Nat.mod_self]

private theorem predecessor {m : Nat} (hm : 0 < m) (i : Fin m) :
    ∃ j, cycNext hm j = i := by
  have hi := i.isLt
  by_cases hz : i.val = 0
  · refine ⟨⟨m - 1, by omega⟩, Fin.ext ?_⟩
    change (m - 1 + 1) % m = i.val
    rw [show m - 1 + 1 = m by omega, Nat.mod_self, hz]
  · refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
    change (i.val - 1 + 1) % m = i.val
    rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

private theorem nextTwoNe {m : Nat} (hm : 3 ≤ m) (i : Fin m) :
    cycNext (by omega : 0 < m) (cycNext (by omega) i) ≠ i := by
  intro e
  have h := congrArg Fin.val e
  have hi := i.isLt
  by_cases p : i.val + 1 < m
  · by_cases q : i.val + 1 + 1 < m
    · simp only [nextVal, ite_eq_left p, ite_eq_left q] at h
      omega
    · simp only [nextVal, ite_eq_left p, ite_eq_right q] at h
      omega
  · have q : 0 + 1 < m := by omega
    simp only [nextVal, ite_eq_right p, ite_eq_left q] at h
    omega

private theorem walkInvariant {V : Type} {E : V → V → Prop} {P : V → Prop}
    (edge : ∀ {x y}, E x y → (P x ↔ P y)) {x y : V} (w : Walk E x y) :
    P x ↔ P y := by
  induction w with
  | stay => exact Iff.rfl
  | edge h => exact edge h
  | back _ ih => exact ih.symm
  | join _ _ ih ik => exact ih.trans ik

private theorem mapWalk {U V : Type} {E : U → U → Prop} {R : V → V → Prop}
    (f : U → V) (link : ∀ {x y}, E x y → Walk R (f x) (f y))
    {u v : U} (w : Walk E u v) : Walk R (f u) (f v) := by
  induction w with
  | stay => exact .stay _
  | edge h => exact link h
  | back _ ih => exact .back ih
  | join _ _ ih ik => exact .join ih ik

private theorem indexedWalk {V : Type} {E : V → V → Prop} {m : Nat}
    (hm : 0 < m) (v : Fin m → V) (edge : ∀ i, E (v i) (v (cycNext hm i)))
    (i j : Fin m) : Walk E (v i) (v j) := by
  have go : ∀ k (hk : k < m), Walk E (v ⟨0, hm⟩) (v ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => exact fun _ => .stay _
    | succ k ih =>
      intro hk
      have h : k < m := by omega
      let t : Fin m := ⟨k, h⟩
      have e : cycNext hm t = ⟨k + 1, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
      exact .join (ih h) (.edge (by simpa only [e] using edge t))
  exact .join (.back (go i.val i.isLt)) (go j.val j.isLt)

theorem hamiltonConnected {n : Nat} {E : Fin n → Fin n → Prop} {v : Fin n → Fin n}
    (cycle : IsHamiltonCycle n E v) (x y : Fin n) : Walk E x y := by
  obtain ⟨i, rfl⟩ := cycle.bijective.2 x
  obtain ⟨j, rfl⟩ := cycle.bijective.2 y
  exact indexedWalk _ v cycle.step_adj i j

private theorem orbitChart {n : Nat} (f : Fin n → Fin n) (inj : Function.Injective f)
    (x : Fin n) :
    ∃ (m : Nat) (hp : 0 < m) (v : Fin m → Fin n),
      Function.Injective v ∧ v ⟨0, hp⟩ = x ∧
      ∀ i, f (v i) = v (cycNext hp i) := by
  let g := advance f x
  obtain ⟨m, ⟨i, hi, eq⟩, uniq⟩ := firstRepeat g
  have hp : 0 < m := by omega
  have zero : i = 0 := by
    cases i with
    | zero => rfl
    | succ k =>
      have h : m - 1 + 1 = m := by omega
      have e : f (g k) = f (g (m - 1)) := by
        change g (k + 1) = g (m - 1 + 1)
        simpa only [h] using eq
      have bad := uniq k (m - 1) (by omega) (by omega) (inj e)
      omega
  have close : g m = g 0 := by simpa only [zero] using eq.symm
  refine ⟨m, hp, fun j => g j.val, ?_, rfl, ?_⟩
  · intro a b e
    exact Fin.ext (uniq _ _ a.isLt b.isLt e)
  · intro j
    change g (j.val + 1) = g ((j.val + 1) % m)
    by_cases lt : j.val + 1 < m
    · rw [Nat.mod_eq_of_lt lt]
    · have hj := j.isLt
      rw [show j.val + 1 = m by omega, Nat.mod_self]
      exact close

theorem permutationConnectedIff {n : Nat} (hn : 3 ≤ n) (f : Fin n → Fin n)
    (hf : IsBijective f) :
    (∀ x y, Walk (fun u v => f u = v) x y) ↔
      ∃ v, IsHamiltonCycle n (fun x y => f x = y) v := by
  constructor
  · intro connected
    let root : Fin n := ⟨0, by omega⟩
    obtain ⟨m, hp, v, vi, vzero, step⟩ := orbitChart f (fun {_ _} e => hf.1 _ _ e) root
    let P (y : Fin n) := ∃ i, v i = y
    have stable {a b : Fin n} (e : f a = b) : P a ↔ P b := by
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, (step i).symm.trans e⟩
      · rintro ⟨i, h⟩
        obtain ⟨j, ej⟩ := predecessor hp i
        exact ⟨j, hf.1 _ _ ((step j).trans ((congrArg v ej).trans (h.trans e.symm)))⟩
    have onto (y : Fin n) : P y :=
      (walkInvariant (E := fun a b => f a = b) (P := P) stable (connected root y)).mp
        ⟨_, vzero⟩
    have bij : IsBijective v := ⟨fun _ _ e => vi e, onto⟩
    have size := tbFinSize v bij
    subst m
    exact ⟨v, hn, bij, step⟩
  · rintro ⟨v, h⟩
    exact hamiltonConnected h

def ExactlyTwo {V : Type} (P : V → Prop) : Prop :=
  ∃ l r, l ≠ r ∧ ∀ y, P y ↔ y = l ∨ y = r

structure TwoRegular {n : Nat} (E : Fin n → Fin n → Prop) : Prop where
  symm : ∀ {x y}, E x y → E y x
  loopless : ∀ x, ¬ E x x
  degree : ∀ x, ExactlyTwo (E x)

private theorem onlyTwo {V : Type} {P : V → Prop} (two : ExactlyTwo P)
    {a b c : V} (ha : P a) (hb : P b) (hc : P c) (ne : a ≠ b) : c = a ∨ c = b := by
  obtain ⟨l, r, _, h⟩ := two
  have ea := (h a).mp ha
  have eb := (h b).mp hb
  have ec := (h c).mp hc
  grind

private theorem tourEdge {n m : Nat} {E : Fin n → Fin n → Prop} (reg : TwoRegular E)
    (hm : 3 ≤ m) (v : Fin m → Fin n) (inj : Function.Injective v)
    (step : ∀ i, E (v i) (v (cycNext (by omega : 0 < m) i)))
    (i : Fin m) {y : Fin n} (e : E (v i) y) :
    ∃ j, SameUndirEdge (v i) y (v j) (v (cycNext (by omega : 0 < m) j)) := by
  have hp : 0 < m := by omega
  obtain ⟨j, ej⟩ := predecessor hp i
  have prev : E (v i) (v j) := by simpa only [ej] using reg.symm (step j)
  have ne : v j ≠ v (cycNext hp i) := by
    intro bad
    have eq := inj bad
    exact nextTwoNe hm i (by simpa only [eq] using ej)
  rcases onlyTwo (reg.degree (v i)) prev (step i) e ne with h | h
  · exact ⟨j, Or.inr ⟨congrArg v ej.symm, h⟩⟩
  · exact ⟨i, Or.inl ⟨rfl, h⟩⟩

/-- Start on a specified edge and continue past each vertex by its other edge. -/
private theorem edgeCycle {n : Nat} {E : Fin n → Fin n → Prop}
    (reg : TwoRegular E) (root second : Fin n) (startEdge : E root second) :
    ∃ (m : Nat) (hm : 3 ≤ m) (v : Fin m → Fin n),
      Function.Injective v ∧ v ⟨0, by omega⟩ = root ∧ v ⟨1, by omega⟩ = second ∧
      ∀ i, E (v i) (v (cycNext (by omega : 0 < m) i)) := by
  let Dart := {p : Fin n × Fin n // E p.1 p.2}
  have other (p : Dart) : ∃ y, E p.val.2 y ∧ y ≠ p.val.1 := by
    obtain ⟨a, b, ab, h⟩ := reg.degree p.val.2
    by_cases e : a = p.val.1
    · exact ⟨b, (h b).mpr (Or.inr rfl), fun f => ab (e.trans f.symm)⟩
    · exact ⟨a, (h a).mpr (Or.inl rfl), e⟩
  let move (p : Dart) : Dart :=
    ⟨(p.val.2, Classical.choose (other p)), (Classical.choose_spec (other p)).1⟩
  let start : Dart := ⟨(root, second), startEdge⟩
  let route := advance move start
  let g (i : Nat) := (route i).val.1
  have step (i : Nat) : E (g i) (g (i + 1)) := (route i).property
  have bend (i : Nat) : g i ≠ g (i + 2) := (Classical.choose_spec (other (route i))).2.symm
  obtain ⟨m, ⟨i, hi, ei⟩, uniqueBefore⟩ := firstRepeat g
  have hp : 0 < m := by omega
  have i0 : i = 0 := by
    cases i with
    | zero => rfl
    | succ k =>
      exfalso
      by_cases near : k + 2 = m
      · have loop := step (k + 1)
        rw [show k + 1 + 1 = m from near, ← ei] at loop
        exact reg.loopless _ loop
      have hs : m - 1 + 1 = m := by omega
      have incoming := reg.symm (step (m - 1))
      rw [hs, ← ei] at incoming
      rcases onlyTwo (reg.degree (g (k + 1))) (reg.symm (step k))
          (step (k + 1)) incoming (bend k) with e | e
      · have bad := uniqueBefore (m - 1) k (by omega) (by omega) e
        omega
      · have bad := uniqueBefore (m - 1) (k + 2) (by omega) (by omega) e
        have idx : k + 1 + 2 = m := by omega
        exact bend (k + 1) (by simpa only [idx] using ei)
  have close : g m = g 0 := by simpa only [i0] using ei.symm
  have hm : 3 ≤ m := by
    by_cases one : m = 1
    · have loop := step 0
      have e : g 1 = g 0 := by simpa only [one] using close
      exact False.elim (reg.loopless _ (by simpa only [e] using loop))
    by_cases two : m = 2
    · exact False.elim (bend 0 (by simpa only [two] using close.symm))
    omega
  refine ⟨m, hm, fun t => g t.val, ?_, rfl, rfl, ?_⟩
  · intro t s e
    exact Fin.ext (uniqueBefore _ _ t.isLt s.isLt e)
  · intro t
    change E (g t.val) (g ((t.val + 1) % m))
    by_cases lt : t.val + 1 < m
    · simpa only [Nat.mod_eq_of_lt lt] using step t.val
    · have ht := t.isLt
      have last : t.val + 1 = m := by omega
      rw [last, Nat.mod_self]
      simpa only [last, close] using step t.val

theorem connectedIffHamilton {n : Nat} (hn : 0 < n) {E : Fin n → Fin n → Prop}
    (reg : TwoRegular E) :
    (∀ x y, Walk E x y) ↔ ∃ v, IsHamiltonCycle n E v := by
  constructor
  · intro connected
    let root : Fin n := ⟨0, hn⟩
    obtain ⟨u, _, _, row⟩ := reg.degree root
    obtain ⟨m, hm, v, inj, vzero, _, step⟩ := edgeCycle reg root u ((row u).mpr (Or.inl rfl))
    let P (x : Fin n) := ∃ i, v i = x
    have extend {x y : Fin n} (e : E x y) (hx : P x) : P y := by
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, h | h⟩ := tourEdge reg hm v inj step i e
      · exact ⟨_, h.2.symm⟩
      · exact ⟨_, h.2.symm⟩
    have stable {x y : Fin n} (e : E x y) : P x ↔ P y :=
      ⟨extend e, extend (reg.symm e)⟩
    have bij : IsBijective v := ⟨fun _ _ e => inj e, fun y =>
      (walkInvariant (P := P) stable (connected root y)).mp ⟨_, vzero⟩⟩
    have size := tbFinSize v bij
    subst m
    exact ⟨v, hm, bij, step⟩
  · rintro ⟨v, h⟩
    exact hamiltonConnected h

structure Factors {n : Nat} (adj : Fin n → Fin n → Prop) where
  edge : Fin 3 → Fin n → Fin n → Prop
  regular : ∀ c, TwoRegular (edge c)
  allowed : ∀ {c x y}, edge c x y → adj x y
  cover : ∀ {x y}, adj x y → ∃ c, edge c x y
  unique : ∀ {c k x y}, edge c x y → edge k x y → c = k

theorem Factors.toDecomp {n : Nat} {adj : Fin n → Fin n → Prop} (F : Factors adj)
    (hn : 0 < n) (connected : ∀ c x y, Walk (F.edge c) x y) : HasSimpleThreeDecomp n adj := by
  have tours (c : Fin 3) := (connectedIffHamilton hn (F.regular c)).mp (connected c)
  let v (c : Fin 3) := Classical.choose (tours c)
  have h (c : Fin 3) : IsHamiltonCycle n (F.edge c) (v c) := Classical.choose_spec (tours c)
  have three := (h 0).n_ge_three
  refine ⟨{
    n_ge_three := three
    cyc := v
    is_ham := fun c => ⟨three, (h c).bijective, fun i => F.allowed ((h c).step_adj i)⟩
    edge_disjoint := ?_
    edge_cover := ?_ }⟩
  · intro c k ne i j same
    have e := (h k).step_adj j
    apply ne
    apply F.unique ((h c).step_adj i)
    rcases same with ⟨a, b⟩ | ⟨a, b⟩
    · simpa only [a, b] using e
    · simpa only [a, b] using (F.regular k).symm e
  · intro x y e
    obtain ⟨c, ec⟩ := F.cover e
    obtain ⟨i, rfl⟩ := (h c).bijective.2 x
    obtain ⟨j, ej⟩ := tourEdge (F.regular c) three (v c)
      (fun {_ _} eq => (h c).bijective.1 _ _ eq) (h c).step_adj i ec
    exact ⟨c, j, ej⟩

private def exchange {V : Type} [DecidableEq V] (a b x : V) : V :=
  if x = a then b else if x = b then a else x

private theorem exchangeLeft {V : Type} [DecidableEq V] (a b : V) :
    exchange a b a = b := by simp [exchange]

private theorem exchangeRight {V : Type} [DecidableEq V] (a b : V) :
    exchange a b b = a := by
  by_cases h : b = a
  · subst b
    exact exchangeLeft a a
  · simp [exchange, h]

private theorem exchangeTwice {V : Type} [DecidableEq V] (a b x : V) :
    exchange a b (exchange a b x) = x := by
  by_cases h : x = a
  · subst x
    rw [exchangeLeft, exchangeRight]
  by_cases h2 : x = b
  · subst x
    rw [exchangeRight, exchangeLeft]
  simp [exchange, h, h2]

private theorem exchangeEq {V : Type} [DecidableEq V] (a b x y : V) :
    exchange a b x = y ↔ x = exchange a b y := by
  constructor
  · intro e
    exact (exchangeTwice a b x).symm.trans (congrArg (exchange a b) e)
  · intro e
    exact (congrArg (exchange a b) e).trans (exchangeTwice a b y)

private theorem exchangeInj {V : Type} [DecidableEq V] (a b : V) :
    Function.Injective (exchange a b) := by
  intro x y e
  exact (exchangeTwice a b x).symm.trans
    ((congrArg (exchange a b) e).trans (exchangeTwice a b y))

structure Square {n : Nat} {adj : Fin n → Fin n → Prop} (F : Factors adj) where
  red : Fin 3
  blue : Fin 3
  different : red ≠ blue
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n
  ab : F.edge red a b
  bc : F.edge blue b c
  cd : F.edge red c d
  da : F.edge blue d a

namespace Square

variable {n : Nat} {adj : Fin n → Fin n → Prop} {F : Factors adj}

def border (q : Square F) (x y : Fin n) : Prop :=
  ((x = q.a ∨ x = q.c) ∧ (y = q.b ∨ y = q.d)) ∨
  ((y = q.a ∨ y = q.c) ∧ (x = q.b ∨ x = q.d))

private theorem borderSymm (q : Square F) (x y : Fin n) : q.border x y ↔ q.border y x := by
  unfold border
  exact ⟨Or.symm, Or.symm⟩

private theorem corners (q : Square F) :
    q.a ≠ q.b ∧ q.a ≠ q.c ∧ q.a ≠ q.d ∧ q.b ≠ q.c ∧ q.b ≠ q.d ∧ q.c ≠ q.d := by
  have ends {k x y} (e : F.edge k x y) : x ≠ y := by
    rintro rfl
    exact (F.regular k).loopless _ e
  refine ⟨ends q.ab, ?_, (ends q.da).symm, ends q.bc, ?_, ends q.cd⟩
  · intro e
    exact q.different (F.unique ((F.regular _).symm q.ab) (by rw [e]; exact q.bc))
  · intro e
    exact q.different (F.unique q.ab (by rw [e]; exact (F.regular _).symm q.da))

noncomputable def after (q : Square F) (k : Fin 3) (x y : Fin n) : Prop := by
  classical
  exact if q.border x y then F.edge (exchange q.red q.blue k) x y else F.edge k x y

theorem onBorder (q : Square F) {k : Fin 3} {x y : Fin n} (h : q.border x y) :
    q.after k x y ↔ F.edge (exchange q.red q.blue k) x y := by
  simp only [after, ite_eq_left h]

theorem offBorder (q : Square F) {k : Fin 3} {x y : Fin n} (h : ¬ q.border x y) :
    q.after k x y ↔ F.edge k x y := by
  simp only [after, ite_eq_right h]

private theorem colourAt {k x y} (e : F.edge k x y) (j : Fin 3) :
    F.edge j x y ↔ j = k :=
  ⟨fun h => F.unique h e, fun h => h.symm ▸ e⟩

private theorem switchedRow (q : Square F) (k : Fin 3) {x u v : Fin n}
    (red : F.edge q.red x u) (blue : F.edge q.blue x v)
    (row : ∀ y, q.border x y ↔ y = u ∨ y = v) : ExactlyTwo (q.after k x) := by
  have rowEq (y : Fin n) : q.after k x y ↔ F.edge k x (exchange u v y) := by
    by_cases leftHit : y = u
    · subst y
      rw [q.onBorder ((row u).mpr (Or.inl rfl)), exchangeLeft,
        colourAt red, colourAt blue, exchangeEq, exchangeLeft]
    by_cases rightHit : y = v
    · subst y
      rw [q.onBorder ((row v).mpr (Or.inr rfl)), exchangeRight,
        colourAt blue, colourAt red, exchangeEq, exchangeRight]
    have haway : ¬ q.border x y := fun h => ((row y).mp h).elim leftHit rightHit
    simpa only [exchange, ite_eq_right leftHit, ite_eq_right rightHit] using
      (q.offBorder (k := k) haway)
  obtain ⟨s, t, st, pairs⟩ := (F.regular k).degree x
  exact ⟨exchange u v s, exchange u v t, fun h => st (exchangeInj u v h), fun y =>
    (rowEq y).trans ((pairs _).trans (or_congr (exchangeEq u v y s) (exchangeEq u v y t)))⟩

noncomputable def flip (q : Square F) : Factors adj where
  edge := q.after
  regular := fun k => {
    symm := by
      intro x y e
      by_cases h : q.border x y
      · exact (q.onBorder ((q.borderSymm x y).mp h)).mpr
          ((F.regular _).symm ((q.onBorder h).mp e))
      · exact (q.offBorder (fun t => h ((q.borderSymm x y).mpr t))).mpr
          ((F.regular _).symm ((q.offBorder h).mp e))
    loopless := by
      intro x e
      by_cases h : q.border x x
      · exact (F.regular _).loopless _ ((q.onBorder h).mp e)
      · exact (F.regular _).loopless _ ((q.offBorder h).mp e)
    degree := by
      intro x
      obtain ⟨ab, _, ad, bc, _, cd⟩ := q.corners
      by_cases ha : x = q.a
      · subst x
        apply q.switchedRow k q.ab ((F.regular _).symm q.da)
        intro y
        simp [border, ab, ad]
      by_cases hb : x = q.b
      · subst x
        apply q.switchedRow k ((F.regular _).symm q.ab) q.bc
        intro y
        simp [border, ab.symm, bc]
      by_cases hc : x = q.c
      · subst x
        apply q.switchedRow k q.cd ((F.regular _).symm q.bc)
        intro y
        simp [border, bc.symm, cd, or_comm]
      by_cases hd : x = q.d
      · subst x
        apply q.switchedRow k ((F.regular _).symm q.cd) q.da
        intro y
        simp [border, ad.symm, cd.symm, or_comm]
      obtain ⟨s, t, st, pairs⟩ := (F.regular k).degree x
      exact ⟨s, t, st, fun y =>
        (q.offBorder (by simp [border, ha, hb, hc, hd])).trans (pairs y)⟩ }
  allowed := by
    intro k x y e
    by_cases h : q.border x y
    · exact F.allowed ((q.onBorder h).mp e)
    · exact F.allowed ((q.offBorder h).mp e)
  cover := by
    intro x y e
    obtain ⟨k, hk⟩ := F.cover e
    by_cases h : q.border x y
    · refine ⟨exchange q.red q.blue k, (q.onBorder h).mpr ?_⟩
      simpa only [exchangeTwice] using hk
    · exact ⟨k, (q.offBorder h).mpr hk⟩
  unique := by
    intro c k x y ec ek
    by_cases h : q.border x y
    · exact exchangeInj q.red q.blue (F.unique ((q.onBorder h).mp ec) ((q.onBorder h).mp ek))
    · exact F.unique ((q.offBorder h).mp ec) ((q.offBorder h).mp ek)

theorem transfer (q : Square F) {x y : Fin n} (h : q.border x y)
    (e : F.edge q.blue x y) : q.flip.edge q.red x y := by
  apply (q.onBorder h).mpr
  simpa only [exchangeLeft] using e

theorem otherColour (q : Square F) {k : Fin 3} (hr : k ≠ q.red) (hb : k ≠ q.blue)
    (x y : Fin n) : q.flip.edge k x y ↔ F.edge k x y := by
  by_cases h : q.border x y
  · change q.after k x y ↔ F.edge k x y
    simpa only [exchange, ite_eq_right hr, ite_eq_right hb] using (q.onBorder (k := k) h)
  · exact q.offBorder h

end Square

inductive SwitchSequence {n : Nat} {adj : Fin n → Fin n → Prop}
    (reserve : Fin n → Fin n → Prop) : Factors adj → Factors adj → Prop where
  | empty (F : Factors adj) : SwitchSequence reserve F F
  | next {F G : Factors adj} (earlier : SwitchSequence reserve F G) (q : Square G) :
      (∀ {x y}, reserve x y → ¬ q.border x y) → SwitchSequence reserve F q.flip

theorem SwitchSequence.preserves {n : Nat} {adj : Fin n → Fin n → Prop}
    {reserve : Fin n → Fin n → Prop} {F G : Factors adj}
    (seq : SwitchSequence reserve F G) {x y : Fin n} (h : reserve x y) (k : Fin 3) :
    G.edge k x y ↔ F.edge k x y := by
  induction seq with
  | empty => exact Iff.rfl
  | next _ q disjoint ih => exact (q.offBorder (disjoint h)).trans ih

def Square.afterSequence {n : Nat} {adj : Fin n → Fin n → Prop} {F G : Factors adj}
    (q : Square F) (seq : SwitchSequence q.border F G) : Square G where
  red := q.red
  blue := q.blue
  different := q.different
  a := q.a
  b := q.b
  c := q.c
  d := q.d
  ab := (seq.preserves (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩ : q.border q.a q.b) q.red).mpr q.ab
  bc := (seq.preserves (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩ : q.border q.b q.c) q.blue).mpr q.bc
  cd := (seq.preserves (Or.inl ⟨Or.inr rfl, Or.inr rfl⟩ : q.border q.c q.d) q.red).mpr q.cd
  da := (seq.preserves (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩ : q.border q.d q.a) q.blue).mpr q.da

private theorem mapFrom {V : Type} {E R : V → V → Prop} (root : V)
    (link : ∀ {x y}, Walk E root x → E x y → Walk R x y)
    {u v : V} (w : Walk E u v) : Walk E root u → Walk R u v := by
  induction w with
  | stay => exact fun _ => .stay _
  | edge h => exact fun p => link p h
  | back p ih => exact fun t => .back (ih (.join t (.back p)))
  | join p _ ih ik => exact fun t => .join (ih t) (ik (.join t p))

theorem detour {n : Nat} {E : Fin n → Fin n → Prop} (reg : TwoRegular E)
    {a b : Fin n} (ab : E a b) :
    Walk (fun x y => E x y ∧ ¬ SameUndirEdge x y a b) a b := by
  obtain ⟨m, hm, v, inj, va, vb, steps⟩ := edgeCycle reg a b ab
  let z : Fin m := ⟨0, by omega⟩
  let s : Fin m := ⟨1, by omega⟩
  let last : Fin m := ⟨m - 1, by omega⟩
  let R (x y : Fin n) := E x y ∧ ¬ SameUndirEdge x y a b
  have keep (i : Fin m) (hi : i.val ≠ 0) : R (v i) (v (cycNext (by omega) i)) := by
    refine ⟨steps i, ?_⟩
    rintro (⟨eq, _⟩ | ⟨eq, ret⟩)
    · exact hi (congrArg Fin.val (inj (eq.trans va.symm)))
    · have e : i = s := inj (eq.trans vb.symm)
      have f : cycNext (by omega : 0 < m) i = z := inj (ret.trans va.symm)
      have val := congrArg Fin.val f
      rw [e] at val
      change (1 + 1) % m = 0 at val
      rw [Nat.mod_eq_of_lt (show 1 + 1 < m by omega)] at val
      omega
  have go : ∀ k (hk : k + 1 < m), Walk R (v s) (v ⟨k + 1, hk⟩) := by
    intro k
    induction k with
    | zero => exact fun _ => .stay _
    | succ k ih =>
      intro hk
      let t : Fin m := ⟨k + 1, by omega⟩
      have e : cycNext (by omega : 0 < m) t = ⟨k + 1 + 1, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
      have rt := keep t (by change k + 1 ≠ 0; omega)
      exact .join (ih t.isLt) (.edge (by simpa only [e] using rt))
  have pre : Walk R (v s) (v last) := by
    have h := go (m - 2) (by omega)
    simpa only [last, show m - 2 + 1 = m - 1 by omega] using h
  have close : cycNext (by omega : 0 < m) last = z := by
    apply Fin.ext
    change (m - 1 + 1) % m = 0
    rw [show m - 1 + 1 = m by omega, Nat.mod_self]
  have tail := keep last (by change m - 1 ≠ 0; omega)
  have w : Walk R (v z) (v s) := .back (.join pre (.edge (by simpa only [close] using tail)))
  simpa only [z, s, va, vb] using w

private theorem twoCuts {n : Nat} {E : Fin n → Fin n → Prop} (reg : TwoRegular E)
    {a b c d : Fin n} (ab : E a b) (cd : E c d) (sep : ¬ Walk E a c) :
    Walk (fun x y => E x y ∧ ¬ SameUndirEdge x y a b ∧ ¬ SameUndirEdge x y c d) a b := by
  let R (x y : Fin n) := E x y ∧ ¬ SameUndirEdge x y a b
  have p : Walk R a b := detour reg ab
  refine mapFrom a (E := R) ?_ p (.stay _)
  intro x y wx e
  have path : Walk E a x := mapWalk (E := R) (R := E) id (fun h => Walk.edge h.1) wx
  refine .edge ⟨e.1, e.2, ?_⟩
  rintro (⟨eq, _⟩ | ⟨eq, _⟩)
  · exact sep (eq ▸ path)
  · exact sep (.join (eq ▸ path) (.back (.edge cd)))

namespace Square

variable {n : Nat} {adj : Fin n → Fin n → Prop} {F : Factors adj}

private theorem retainRed (q : Square F) {x y : Fin n} (e : F.edge q.red x y)
    (ab : ¬ SameUndirEdge x y q.a q.b) (cd : ¬ SameUndirEdge x y q.c q.d) :
    q.flip.edge q.red x y := by
  apply (q.offBorder (k := q.red) ?_).mpr e
  intro h
  have which : SameUndirEdge x y q.b q.c ∨ SameUndirEdge x y q.d q.a := by
    unfold border at h
    simp only [SameUndirEdge] at ab cd ⊢
    grind
  apply q.different
  apply F.unique e
  rcases which with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact q.bc
  · exact (F.regular _).symm q.bc
  · exact q.da
  · exact (F.regular _).symm q.da

private theorem joinedRelation (q : Square F)
    (ab : Walk (q.flip.edge q.red) q.a q.b) (cd : Walk (q.flip.edge q.red) q.c q.d)
    (x y : Fin n) :
    Walk (q.flip.edge q.red) x y ↔
      Walk (fun u v => F.edge q.red u v ∨ (u = q.a ∧ v = q.c)) x y := by
  let E := F.edge q.red
  let R (u v : Fin n) := E u v ∨ (u = q.a ∧ v = q.c)
  let N := q.flip.edge q.red
  have ac : Walk N q.a q.c := .join ab (.edge (q.transfer
    (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩ : q.border q.b q.c) q.bc))
  have old {u v : Fin n} (h : E u v) : Walk N u v := by
    by_cases p : SameUndirEdge u v q.a q.b
    · rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ab
      · exact .back ab
    by_cases t : SameUndirEdge u v q.c q.d
    · rcases t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact cd
      · exact .back cd
    exact .edge (q.retainRed h p t)
  have reach {z : Fin n} (h : z = q.a ∨ z = q.b ∨ z = q.c ∨ z = q.d) :
      Walk R q.a z := by
    rcases h with rfl | rfl | rfl | rfl
    · exact .stay _
    · exact .edge (Or.inl q.ab)
    · exact .edge (Or.inr ⟨rfl, rfl⟩)
    · exact .join (.edge (Or.inr ⟨rfl, rfl⟩)) (.edge (Or.inl q.cd))
  constructor
  · apply mapWalk (E := N) (R := R) id
    intro u v e
    by_cases hit : q.border u v
    · unfold border at hit
      exact .join (.back (reach (by grind))) (reach (by grind))
    · exact .edge (Or.inl ((q.offBorder hit).mp e))
  · apply mapWalk (E := R) (R := N) id
    rintro u v (e | ⟨rfl, rfl⟩)
    · exact old e
    · exact ac

theorem joinsComponents (q : Square F) (sep : ¬ Walk (F.edge q.red) q.a q.c) (x y : Fin n) :
    Walk (q.flip.edge q.red) x y ↔
      Walk (fun u v => F.edge q.red u v ∨ (u = q.a ∧ v = q.c)) x y := by
  let N := q.flip.edge q.red
  have ab : Walk N q.a q.b := mapWalk
    (E := fun u v => F.edge q.red u v ∧ ¬ SameUndirEdge u v q.a q.b ∧ ¬ SameUndirEdge u v q.c q.d)
    (R := N) id (fun h => Walk.edge (q.retainRed h.1 h.2.1 h.2.2))
    (twoCuts (F.regular _) q.ab q.cd sep)
  have cd : Walk N q.c q.d := mapWalk
    (E := fun u v => F.edge q.red u v ∧ ¬ SameUndirEdge u v q.c q.d ∧ ¬ SameUndirEdge u v q.a q.b)
    (R := N) id (fun h => Walk.edge (q.retainRed h.1 h.2.2 h.2.1))
    (twoCuts (F.regular _) q.cd q.ab (fun h => sep (.back h)))
  exact q.joinedRelation ab cd x y

private theorem reachesTail (f : Fin n → Fin n) (inj : Function.Injective f) (u : Fin n) :
    ∃ k, advance f (f u) k = u := by
  have cancel (i k : Nat) :
      advance f u i = advance f u (k + i) → u = advance f u k := by
    induction i with
    | zero => exact id
    | succ i ih => exact fun e => ih (inj e)
  obtain ⟨m, ⟨i, hi, e⟩, _⟩ := firstRepeat (advance f u)
  have h := cancel i (m - i) (by simpa only [show m - i + i = m by omega] using e)
  have shift (k : Nat) : advance f (f u) k = advance f u (k + 1) := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg f ih
  refine ⟨m - i - 1, ?_⟩
  rw [shift, show m - i - 1 + 1 = m - i by omega]
  exact h.symm

theorem parallelArcs (q : Square F) (f : Fin n → Fin n) (inj : Function.Injective f)
    (long : ∀ x, f (f x) ≠ x) (step : ∀ x, F.edge q.red x (f x))
    (fab : f q.a = q.b) (fdc : f q.d = q.c) (x y : Fin n) :
    Walk (q.flip.edge q.red) x y ↔
      Walk (fun u v => F.edge q.red u v ∨ (u = q.a ∧ v = q.c)) x y := by
  let N := q.flip.edge q.red
  have pathToA {z : Fin n} (h : z = q.a ∨ z = q.d) : Walk N z q.a := by
    rcases h with rfl | rfl
    · exact .stay _
    · exact .edge (q.transfer (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩) q.da)
  have returnPath (u : Fin n) (hu : u = q.a ∨ u = q.d) : Walk N (f u) u := by
    let g := advance f (f u)
    obtain ⟨j, hj⟩ := reachesTail f inj u
    have hit : g j = q.a ∨ g j = q.d := by
      change advance f (f u) j = q.a ∨ advance f (f u) j = q.d
      rw [hj]
      exact hu
    obtain ⟨m, hm, minimalHit⟩ := leastIndex (P := fun k => g k = q.a ∨ g k = q.d) hit
    have go : ∀ k, k ≤ m → Walk N (f u) (g k) := by
      intro k
      induction k with
      | zero => exact fun _ => .stay _
      | succ k ih =>
        intro hk
        have no := minimalHit k (by omega)
        apply Walk.join (ih (by omega))
        apply Walk.edge
        apply q.retainRed (step (g k))
        · rintro (⟨h, _⟩ | ⟨h, e⟩)
          · exact no (Or.inl h)
          · exact long q.a (by rw [fab, ← h]; exact e)
        · rintro (⟨h, e⟩ | ⟨h, _⟩)
          · exact long q.d (by rw [fdc, ← h]; exact e)
          · exact no (Or.inr h)
    exact .join (go m (Nat.le_refl m)) (.join (pathToA hm) (.back (pathToA hu)))
  have ab := Walk.back (returnPath q.a (Or.inl rfl))
  have cd := returnPath q.d (Or.inr rfl)
  exact q.joinedRelation (by simpa only [fab] using ab) (by simpa only [fdc] using cd) x y

end Square

private theorem dartEndpoints {V : Type} (a z : V) (p : List V) {u v : V}
    (edge : (u, v) ∈ Switch.darts a p z) :
    u ∈ Switch.segment a p z ∧ v ∈ Switch.segment a p z := by
  induction p generalizing a with
  | nil =>
    have eq : (u, v) = (a, z) := List.mem_singleton.mp edge
    have hu := congrArg Prod.fst eq
    have hv := congrArg Prod.snd eq
    change u = a at hu
    change v = z at hv
    subst u
    subst v
    simp [Switch.segment]
  | cons t p ih =>
    rcases List.mem_cons.mp edge with h | h
    · have hu := congrArg Prod.fst h
      have hv := congrArg Prod.snd h
      change u = a at hu
      change v = t at hv
      subst u
      subst v
      simp [Switch.segment]
    · obtain ⟨hu, hv⟩ := ih t h
      exact ⟨List.mem_cons_of_mem a hu, List.mem_cons_of_mem a hv⟩

theorem Square.coherentHamilton {n : Nat} {adj : Fin n → Fin n → Prop}
    {F : Factors adj} (q : Square F) (hn : 3 ≤ n) (p s : List (Fin n))
    (inventory : (Switch.segment q.b p q.d ++ Switch.segment q.c s q.a).Perm (List.finRange n))
    (lo : ∀ e ∈ Switch.darts q.b p q.d, F.edge q.red e.1 e.2)
    (hi : ∀ e ∈ Switch.darts q.c s q.a, F.edge q.red e.1 e.2) :
    ∃ v, IsHamiltonCycle n (q.flip.edge q.red) v := by
  let U := Switch.segment q.b p q.d
  let T := Switch.segment q.c s q.a
  have nd : (U ++ T).Nodup := inventory.nodup_iff.mpr (List.nodup_finRange n)
  have disj (x : Fin n) (hx : x ∈ U) (ht : x ∈ T) : False :=
    (List.nodup_append.mp nd).2.2 x hx x ht rfl
  have ub : q.b ∈ U := List.mem_cons_self ..
  have ud : q.d ∈ U := by simp [U, Switch.segment]
  have tc : q.c ∈ T := List.mem_cons_self ..
  have ta : q.a ∈ T := by simp [T, Switch.segment]
  have freeU {x y : Fin n} (hx : x ∈ U) (hy : y ∈ U) : ¬ q.border x y := by
    rintro (⟨(h | h), _⟩ | ⟨(h | h), _⟩)
    · exact disj _ (h ▸ hx) ta
    · exact disj _ (h ▸ hx) tc
    · exact disj _ (h ▸ hy) ta
    · exact disj _ (h ▸ hy) tc
  have freeT {x y : Fin n} (hx : x ∈ T) (hy : y ∈ T) : ¬ q.border x y := by
    rintro (⟨_, (h | h)⟩ | ⟨_, (h | h)⟩)
    · exact disj _ ub (h ▸ hy)
    · exact disj _ ud (h ▸ hy)
    · exact disj _ ub (h ▸ hx)
    · exact disj _ ud (h ▸ hx)
  let N := q.flip.edge q.red
  have l {x y} (e : (x, y) ∈ Switch.darts q.b p q.d) : N x y := by
    obtain ⟨hx, hy⟩ := dartEndpoints _ _ _ e
    exact (q.offBorder (freeU hx hy)).mpr (lo _ e)
  have r {x y} (e : (x, y) ∈ Switch.darts q.c s q.a) : N x y := by
    obtain ⟨hx, hy⟩ := dartEndpoints _ _ _ e
    exact (q.offBorder (freeT hx hy)).mpr (hi _ e)
  let es := Switch.reversed (Switch.darts q.b p q.d) ++
    (q.b, q.c) :: (Switch.darts q.c s q.a ++ [(q.a, q.d)])
  have permitted {x y : Fin n} (e : (x, y) ∈ es) : N x y := by
    rcases List.mem_append.mp e with low | rest
    · obtain ⟨⟨a, b⟩, hab, eq⟩ := List.mem_map.mp (List.mem_reverse.mp low)
      change (b, a) = (x, y) at eq
      cases eq
      exact (q.flip.regular q.red).symm (l hab)
    · rcases List.mem_cons.mp rest with pair | rest
      · cases pair
        exact q.transfer (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩) q.bc
      · rcases List.mem_append.mp rest with high | last
        · exact r high
        · have eq := List.mem_singleton.mp last
          cases eq
          exact q.transfer (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩) ((F.regular _).symm q.da)
  obtain ⟨v, hv⟩ := Switch.coherent_finish hn q.a q.b q.d q.c p s inventory
  refine ⟨v, hn, hv.bijective, ?_⟩
  intro i
  rcases hv.step_adj i with e | e
  · exact permitted e
  · exact (q.flip.regular q.red).symm (permitted e)

local instance (A : FinAbelianGroup) : Std.Associative A.add := ⟨A.add_assoc⟩
local instance (A : FinAbelianGroup) : Std.Commutative A.add := ⟨A.add_comm⟩

def directionEdge (A : FinAbelianGroup) (s x y : Fin A.order) : Prop :=
  A.add x s = y ∨ A.add y s = x

private theorem directionRow (A : FinAbelianGroup) (s x y : Fin A.order) :
    directionEdge A s x y ↔ y = A.add x s ∨ y = A.add x (A.neg s) := by
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [← h, A.add_assoc, A.add_right_neg, A.add_zero])
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (by rw [A.add_assoc, A.add_left_neg, A.add_zero])

def initial {A : FinAbelianGroup} {S : SixRegCayley A} (D : Directions A S) :
    Factors (CayleyAdj A S.gens) where
  edge := fun k => directionEdge A (D.dir k)
  regular := fun k => {
    symm := Or.symm
    loopless := by
      intro x e
      obtain ⟨r, er⟩ := D.named k
      rcases e with h | h <;>
        exact S.adj_irrefl x ⟨r, by simpa only [er] using h⟩
    degree := by
      intro x
      obtain ⟨r, er⟩ := D.named k
      have nz : D.dir k ≠ A.zero := er ▸ S.gens_ne_zero r
      refine ⟨A.add x (D.dir k), A.add x (A.neg (D.dir k)), ?_, directionRow A _ x⟩
      intro h
      exact D.free k ((A.isInvolution_iff_neg _).mpr ⟨nz, (A.add_left_cancel h).symm⟩) }
  allowed := by
    intro k x y e
    obtain ⟨r, er⟩ := D.named k
    rcases e with h | h
    · exact ⟨r, by simpa only [er] using h⟩
    · exact S.adj_symm ⟨r, by simpa only [er] using h⟩
  cover := by
    rintro x y ⟨r, h⟩
    obtain ⟨k, e | e⟩ := D.cover r
    · exact ⟨k, Or.inl (by simpa only [e] using h)⟩
    · exact ⟨k, (directionRow A _ _ _).mpr (Or.inr (by simpa only [e] using h.symm))⟩
  unique := by
    intro j k x y hj hk
    by_cases same : j = k
    · exact same
    obtain ⟨dif, opp⟩ := D.distinct j k same
    rcases (directionRow A _ _ _).mp hj with e | e <;>
      rcases (directionRow A _ _ _).mp hk with f | f
    · exact False.elim (dif (A.add_left_cancel (e.symm.trans f)))
    · exact False.elim (opp (A.add_left_cancel (e.symm.trans f)))
    · have eq := congrArg A.neg (A.add_left_cancel (e.symm.trans f))
      exact False.elim (opp (by simpa only [A.neg_neg] using eq))
    · have eq := congrArg A.neg (A.add_left_cancel (e.symm.trans f))
      exact False.elim (dif (by simpa only [A.neg_neg] using eq))

def directionSquare {A : FinAbelianGroup} {S : SixRegCayley A} (D : Directions A S)
    (j k : Fin 3) (ne : j ≠ k) (x : Fin A.order) : Square (initial D) where
  red := j
  blue := k
  different := ne
  a := x
  b := A.add x (D.dir j)
  c := A.add (A.add x (D.dir j)) (D.dir k)
  d := A.add x (D.dir k)
  ab := Or.inl rfl
  bc := Or.inl rfl
  cd := Or.inr (by ac_rfl)
  da := Or.inr rfl

private theorem multipleSum (A : FinAbelianGroup) (a : Fin A.order) (i j : Nat) :
    multiple A a (i + j) = A.add (multiple A a i) (multiple A a j) := by
  induction j with
  | zero => simp only [Nat.add_zero, multiple, A.add_zero]
  | succ j ih =>
    change A.add (multiple A a (i + j)) a = A.add (multiple A a i) (A.add (multiple A a j) a)
    rw [ih, A.add_assoc]

private theorem multipleProduct (A : FinAbelianGroup) (a : Fin A.order) (d k : Nat) :
    multiple A (multiple A a d) k = multiple A a (d * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc
      multiple A (multiple A a d) (k + 1) = A.add (multiple A a (d * k)) (multiple A a d) :=
        congrArg (fun x => A.add x (multiple A a d)) ih
      _ = multiple A a (d * k + d) := (multipleSum A a _ _).symm
      _ = multiple A a (d * (k + 1)) := congrArg (multiple A a) (Nat.mul_succ d k).symm

private theorem returnsToZero (A : FinAbelianGroup) (a : Fin A.order) :
    ∃ p, 0 < p ∧ multiple A a p = A.zero := by
  let w := multiple A a
  obtain ⟨m, ⟨i, hi, eq⟩, _⟩ := firstRepeat w
  refine ⟨m - i, by omega, ?_⟩
  apply A.add_left_cancel (x := w i)
  change A.add (multiple A a i) (multiple A a (m - i)) = A.add (multiple A a i) A.zero
  rw [← multipleSum, show i + (m - i) = m by omega, A.add_zero]
  exact eq.symm

private theorem finiteClosed {A : FinAbelianGroup} {P : Fin A.order → Prop}
    (z : P A.zero) (add : ∀ {x y}, P x → P y → P (A.add x y)) : Closed A P := by
  refine ⟨z, add, ?_⟩
  intro x hx
  obtain ⟨p, hp, ep⟩ := returnsToZero A x
  have mult (k : Nat) : P (multiple A x k) := by
    induction k with
    | zero => exact z
    | succ k ih => exact add ih hx
  have e : A.add (multiple A x (p - 1)) x = A.zero := by
    change multiple A x (p - 1 + 1) = A.zero
    simpa only [show p - 1 + 1 = p by omega] using ep
  have eq := A.add_right_cancel (e.trans (A.add_left_neg x).symm)
  exact eq ▸ mult (p - 1)

theorem memberIffMultiple (A : FinAbelianGroup) (a x : Fin A.order) :
    CyclicMember A a x ↔ ∃ k, multiple A a k = x := by
  let P (y : Fin A.order) := ∃ k, multiple A a k = y
  have cl : Closed A P := by
    apply finiteClosed (P := P) ⟨0, rfl⟩
    rintro u v ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨i + j, multipleSum A a i j⟩
  constructor
  · intro h
    induction h with
    | zero => exact cl.zero
    | generator => exact ⟨1, A.zero_add a⟩
    | plus _ _ ih ik => exact cl.plus ih ik
    | minus _ ih => exact cl.minus ih
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => exact .zero
    | succ k ih => exact .plus ih .generator

private theorem complementClosed (A : FinAbelianGroup) (S : SixRegCayley A) (a : Fin A.order) :
    Closed A (ComplementMember A S a) := by
  apply finiteClosed (P := ComplementMember A S a) .zero
  intro x y hx hy
  induction hy with
  | zero => simpa only [A.add_zero] using hx
  | step r _ pos neg ih =>
    rw [← A.add_assoc]
    exact .step r ih pos neg

private theorem horizontalGen {A : FinAbelianGroup} {S : SixRegCayley A}
    {a : Fin A.order} (r : Fin 6) (p : S.gens r ≠ a) (m : S.gens r ≠ A.neg a) :
    ComplementMember A S a (S.gens r) := by
  simpa only [A.zero_add] using
    (ComplementMember.step (A := A) (S := S) (c := a) r .zero p m)

private theorem spans {A : FinAbelianGroup} {S : SixRegCayley A} {P : Fin A.order → Prop}
    (cl : Closed A P) (gen : ∀ r, P (S.gens r)) (x : Fin A.order) : P x := by
  have go {u v} (w : CayleyReach A S.gens u v) : P u → P v := by
    induction w with
    | refl => exact id
    | step _ e ih =>
      obtain ⟨r, rfl⟩ := e
      exact fun h => cl.plus (ih h) (gen r)
  exact go (S.connected A.zero x) cl.zero

private theorem complementTotal {A : FinAbelianGroup} {S : SixRegCayley A} {a : Fin A.order}
    (ha : ComplementMember A S a a) : ∀ x, ComplementMember A S a x := by
  let cl := complementClosed A S a
  intro x
  apply spans (S := S) cl (x := x)
  intro r
  by_cases p : S.gens r = a
  · exact p.symm ▸ ha
  by_cases m : S.gens r = A.neg a
  · exact m.symm ▸ cl.minus ha
  exact horizontalGen r p m

theorem directionWalk {A : FinAbelianGroup} (s x y : Fin A.order) :
    Walk (directionEdge A s) x y ↔ ∃ h, CyclicMember A s h ∧ A.add x h = y := by
  constructor
  · intro w
    induction w with
    | stay z => exact ⟨A.zero, .zero, A.add_zero z⟩
    | @edge u v e =>
      rcases e with eq | eq
      · exact ⟨s, .generator, eq⟩
      · exact ⟨A.neg s, .minus .generator, by rw [← eq, A.add_assoc, A.add_right_neg, A.add_zero]⟩
    | back _ ih =>
      obtain ⟨k, hk, e⟩ := ih
      exact ⟨A.neg k, .minus hk, by rw [← e, A.add_assoc, A.add_right_neg, A.add_zero]⟩
    | join _ _ ih ik =>
      obtain ⟨k, hk, rfl⟩ := ih
      obtain ⟨l, hl, rfl⟩ := ik
      exact ⟨A.add k l, .plus hk hl, (A.add_assoc _ _ _).symm⟩
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨k, rfl⟩ := (memberIffMultiple A s h).mp hh
    clear hh
    induction k with
    | zero => simpa only [multiple, A.add_zero] using (Walk.stay (E := directionEdge A s) x)
    | succ k ih => exact .join ih (.edge (Or.inl (A.add_assoc _ _ _)))

theorem layerSquareRed {A : FinAbelianGroup} {S : SixRegCayley A} (D : Directions A S)
    {b c : Fin 3} (bc : b ≠ c) (u x y : Fin A.order) :
    let q := directionSquare D b c bc u
    Walk (q.flip.edge b) x y ↔ Walk (fun v w =>
      directionEdge A (D.dir b) v w ∨ (v = q.a ∧ w = q.c)) x y := by
  let q := directionSquare D b c bc u
  let f (v : Fin A.order) := A.add v (D.dir b)
  have inj : Function.Injective f := fun {_ _} e => A.add_right_cancel e
  obtain ⟨r, er⟩ := D.named b
  have nz : D.dir b ≠ A.zero := er ▸ S.gens_ne_zero r
  have long (v : Fin A.order) : f (f v) ≠ v := by
    intro e
    apply D.free b
    refine ⟨nz, A.add_left_cancel (x := v) ?_⟩
    change A.add v (A.add (D.dir b) (D.dir b)) = A.add v A.zero
    rw [← A.add_assoc, A.add_zero]
    exact e
  exact q.parallelArcs f inj long (fun _ => Or.inl rfl) rfl
    (by
      change A.add (A.add u (D.dir c)) (D.dir b) = A.add (A.add u (D.dir b)) (D.dir c)
      ac_rfl) x y

theorem squareConnectsTwoCosets {A : FinAbelianGroup} {S : SixRegCayley A}
    (D : Directions A S) {b c : Fin 3} (bc : b ≠ c) (u x y : Fin A.order)
    (hx : ∃ h, CyclicMember A (D.dir b) h ∧
      (A.add u h = x ∨ A.add (A.add u (D.dir c)) h = x))
    (hy : ∃ h, CyclicMember A (D.dir b) h ∧
      (A.add u h = y ∨ A.add (A.add u (D.dir c)) h = y)) :
    Walk ((directionSquare D b c bc u).flip.edge b) x y := by
  let q := directionSquare D b c bc u
  let R (v w : Fin A.order) := directionEdge A (D.dir b) v w ∨ (v = q.a ∧ w = q.c)
  have along {v w : Fin A.order} (h : Walk (directionEdge A (D.dir b)) v w) :
      Walk R v w := mapWalk (E := directionEdge A (D.dir b)) (R := R) (fun v => v) (fun t => Walk.edge (Or.inl t)) h
  have cross : Walk R u (A.add u (D.dir c)) := by
    refine .join (.edge (Or.inr ⟨rfl, rfl⟩ : R u q.c)) (.edge (Or.inl (Or.inr ?_)))
    change A.add (A.add u (D.dir c)) (D.dir b) = A.add (A.add u (D.dir b)) (D.dir c)
    ac_rfl
  have reach {z : Fin A.order} (hz : ∃ h, CyclicMember A (D.dir b) h ∧
      (A.add u h = z ∨ A.add (A.add u (D.dir c)) h = z)) : Walk R u z := by
    obtain ⟨h, hh, e | e⟩ := hz
    · exact along ((directionWalk _ _ _).mpr ⟨h, hh, e⟩)
    · exact .join cross (along ((directionWalk _ _ _).mpr ⟨h, hh, e⟩))
  exact (layerSquareRed D bc u x y).mpr (.join (.back (reach hx)) (reach hy))

abbrev HLabel (A : FinAbelianGroup) (S : SixRegCayley A) (a : Fin A.order) :=
  {h : Fin A.order // ComplementMember A S a h}

def embedLayer {A : FinAbelianGroup} {S : SixRegCayley A} {a : Fin A.order} {d : Nat}
    (p : HLabel A S a × Fin d) : Fin A.order := layerVertex A a p.1.val p.2.val

structure LayerChart (A : FinAbelianGroup) (S : SixRegCayley A) (a : Fin A.order) where
  d : Nat
  positive : 0 < d
  mem_multiple : ∀ k, ComplementMember A S a (multiple A a k) ↔ d ∣ k
  bijective : IsBijective (embedLayer (A := A) (S := S) (a := a) (d := d))

theorem layersExist (A : FinAbelianGroup) (S : SixRegCayley A) (a : Fin A.order) :
    Nonempty (LayerChart A S a) := by
  let H := ComplementMember A S a
  let w := multiple A a
  have cl : Closed A H := complementClosed A S a
  obtain ⟨p, hp, ep⟩ := returnsToZero A a
  have seed : 0 < p ∧ H (w p) := ⟨hp, by change H (multiple A a p); rw [ep]; exact cl.zero⟩
  obtain ⟨d, ⟨hd, twist⟩, minimal⟩ := leastIndex (P := fun k => 0 < k ∧ H (w k)) seed
  have blocks (k : Nat) : H (w (d * k)) := by
    induction k with
    | zero => exact cl.zero
    | succ k ih =>
      rw [Nat.mul_succ]
      change H (multiple A a (d * k + d))
      rw [multipleSum A a (d * k) d]
      exact cl.plus ih twist
  have divided (k : Nat) : H (w k) ↔ d ∣ k := by
    constructor
    · intro hk
      apply Nat.dvd_iff_mod_eq_zero.mpr
      by_cases z : k % d = 0
      · exact z
      have splitSum : A.add (w (k % d)) (w (d * (k / d))) = w k :=
        (multipleSum A a _ _).symm.trans (congrArg w (Nat.mod_add_div k d))
      have erase : A.add (w k) (A.neg (w (d * (k / d)))) = w (k % d) := by
        rw [← splitSum, A.add_assoc, A.add_right_neg, A.add_zero]
      have hrem : H (w (k % d)) := erase ▸ cl.plus hk (cl.minus (blocks (k / d)))
      exact False.elim (minimal _ (Nat.mod_lt _ hd) ⟨by omega, hrem⟩)
    · rintro ⟨t, rfl⟩
      exact blocks t
  have noOverlap {h l : Fin A.order} (hh : H h) (hl : H l) {i j : Nat}
      (hij : i < j) (hj : j < d) (eq : A.add h (w i) = A.add l (w j)) : False := by
    have diff : A.add l (w (j - i)) = h := by
      apply A.add_right_cancel (x := w i)
      calc
        A.add (A.add l (w (j - i))) (w i) = A.add l (w j) := by
          rw [A.add_assoc, ← multipleSum, show j - i + i = j by omega]
        _ = A.add h (w i) := eq.symm
    have subtract : A.add h (A.neg l) = w (j - i) := by
      rw [← diff, A.add_comm l (w (j - i)), A.add_assoc, A.add_right_neg, A.add_zero]
    exact minimal _ (by omega) ⟨by omega, subtract ▸ cl.plus hh (cl.minus hl)⟩
  let P (x : Fin A.order) := ∃ h k, H h ∧ A.add h (w k) = x
  have hull : Closed A P := by
    apply finiteClosed (P := P) ⟨A.zero, 0, cl.zero, A.zero_add _⟩
    rintro x y ⟨h, i, hh, rfl⟩ ⟨l, j, hl, rfl⟩
    refine ⟨A.add h l, i + j, cl.plus hh hl, ?_⟩
    change A.add (A.add h l) (multiple A a (i + j)) = _
    rw [multipleSum]
    ac_rfl
  have pa : P a := ⟨A.zero, 1, cl.zero, (A.zero_add _).trans (A.zero_add _)⟩
  have allReps (x : Fin A.order) : P x := by
    apply spans (S := S) hull (x := x)
    intro r
    by_cases pos : S.gens r = a
    · exact pos.symm ▸ pa
    by_cases neg : S.gens r = A.neg a
    · exact neg.symm ▸ hull.minus pa
    exact ⟨S.gens r, 0, horizontalGen r pos neg, A.add_zero _⟩
  refine ⟨⟨d, hd, divided, ⟨?_, ?_⟩⟩⟩
  · rintro ⟨h, i⟩ ⟨l, j⟩ eq
    change A.add h.val (w i.val) = A.add l.val (w j.val) at eq
    have heq : i = j := by
      apply Fin.ext
      by_cases lt : i.val < j.val
      · exact False.elim (noOverlap h.property l.property lt j.isLt eq)
      by_cases gt : j.val < i.val
      · exact False.elim (noOverlap l.property h.property gt i.isLt eq.symm)
      omega
    subst j
    exact Prod.ext (Subtype.ext (A.add_right_cancel eq)) rfl
  · intro x
    obtain ⟨h, k, hh, hk⟩ := allReps x
    let l : HLabel A S a := ⟨A.add h (w (d * (k / d))), cl.plus hh (blocks _)⟩
    refine ⟨(l, ⟨k % d, Nat.mod_lt _ hd⟩), ?_⟩
    change A.add (A.add h (w (d * (k / d)))) (w (k % d)) = x
    rw [A.add_assoc, A.add_comm (w (d * (k / d))) (w (k % d)), ← multipleSum,
      Nat.mod_add_div]
    exact hk

namespace LayerChart

variable {A : FinAbelianGroup} {S : SixRegCayley A} {a : Fin A.order}

noncomputable def layer (L : LayerChart A S a) (x : Fin A.order) : Fin L.d :=
  (Classical.choose (L.bijective.2 x)).2

theorem layer_embed (L : LayerChart A S a) (h : HLabel A S a) (i : Fin L.d) :
    L.layer (embedLayer (h, i)) = i :=
  congrArg Prod.snd
    (L.bijective.1 _ _ (Classical.choose_spec (L.bijective.2 (embedLayer (h, i)))))

theorem horizontal (L : LayerChart A S a) {s : Fin A.order} (hs : ComplementMember A S a s)
    (x : Fin A.order) : L.layer (A.add x s) = L.layer x := by
  obtain ⟨⟨h, i⟩, rfl⟩ := L.bijective.2 x
  let l : HLabel A S a := ⟨A.add h.val s, (complementClosed A S a).plus h.property hs⟩
  have e : A.add (embedLayer (h, i)) s = embedLayer (l, i) := by
    change A.add (A.add h.val (multiple A a i.val)) s =
      A.add (A.add h.val s) (multiple A a i.val)
    ac_rfl
  rw [e, L.layer_embed, L.layer_embed]

theorem forward (L : LayerChart A S a) (h : HLabel A S a) (i : Fin L.d)
    (hi : i.val + 1 < L.d) :
    A.add (embedLayer (h, i)) a = embedLayer (h, (⟨i.val + 1, hi⟩ : Fin L.d)) :=
  A.add_assoc _ _ _

theorem wrap (L : LayerChart A S a) (h : HLabel A S a) :
    A.add (layerVertex A a h.val (L.d - 1)) a =
      layerVertex A a (A.add h.val (multiple A a L.d)) 0 :=
  layer_wrap A a h.val L.positive

theorem intersection (L : LayerChart A S a) (x : Fin A.order) :
    ComplementMember A S a x ∧ CyclicMember A a x ↔ CyclicMember A (multiple A a L.d) x := by
  constructor
  · rintro ⟨hH, hK⟩
    obtain ⟨j, rfl⟩ := (memberIffMultiple A a x).mp hK
    obtain ⟨k, hk⟩ := (L.mem_multiple j).mp hH
    exact (memberIffMultiple A _ _).mpr ⟨k, (multipleProduct A a L.d k).trans
      (congrArg (multiple A a) hk.symm)⟩
  · intro h
    obtain ⟨k, rfl⟩ := (memberIffMultiple A _ _).mp h
    rw [multipleProduct]
    exact ⟨(L.mem_multiple _).mpr ⟨k, rfl⟩, (memberIffMultiple A a _).mpr ⟨_, rfl⟩⟩

theorem proper (L : LayerChart A S a) (h : ¬ ComplementMember A S a a) : 2 ≤ L.d := by
  have hp := L.positive
  by_cases one : L.d = 1
  · apply False.elim
    apply h
    have div : L.d ∣ 1 := ⟨1, by rw [one]⟩
    simpa only [multiple, A.zero_add] using (L.mem_multiple 1).mpr div
  · omega

end LayerChart

private theorem horizontalDirection {A : FinAbelianGroup} {S : SixRegCayley A}
    (D : Directions A S) {i j : Fin 3} (ne : j ≠ i) :
    ComplementMember A S (D.dir i) (D.dir j) := by
  obtain ⟨r, er⟩ := D.named j
  obtain ⟨hp, hm⟩ := D.distinct j i ne
  have h := horizontalGen (a := D.dir i) r (fun e => hp (er.symm.trans e))
    (fun e => hm (er.symm.trans e))
  simpa only [er] using h

private theorem complementSpan {A : FinAbelianGroup} {S : SixRegCayley A}
    (D : Directions A S) (k : Fin 3) {P : Fin A.order → Prop} (cl : Closed A P)
    (others : ∀ l, l ≠ k → P (D.dir l)) {x : Fin A.order}
    (h : ComplementMember A S (D.dir k) x) : P x := by
  induction h with
  | zero => exact cl.zero
  | step r _ hp hm ih =>
    apply cl.plus ih
    obtain ⟨l, e | e⟩ := D.cover r
    · rw [e]
      exact others l (fun eq => hp (e.trans (congrArg D.dir eq)))
    · rw [e]
      exact cl.minus (others l (fun eq => hm (e.trans (congrArg (fun j => A.neg (D.dir j)) eq))))

theorem orderFourRelabel {A : FinAbelianGroup} {S : SixRegCayley A}
    (D : Directions A S) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (Q : DirectionQuotient A (D.dir i)) {op : Fin 4 → Fin 4 → Fin 4}
    (C : QuotientChart Q.B op) (cj : C.elem 2 = Q.proj (D.dir j))
    (ck : C.elem 1 = Q.proj (D.dir k)) (two : op 2 2 = 0)
    (one : op 1 1 = 0 ∨ op 1 1 = 2) :
    ¬ ComplementMember A S (D.dir k) (D.dir k) ∧
      ∀ L : LayerChart A S (D.dir k), L.d = 2 := by
  let u := Q.proj (D.dir j)
  let H := ComplementMember A S (D.dir k)
  let P (x : Fin A.order) := Q.proj x = Q.B.zero ∨ Q.proj x = u
  have du : Q.B.add u u = Q.B.zero := by
    change Q.B.add (Q.proj (D.dir j)) (Q.proj (D.dir j)) = _
    rw [← cj, C.plus, two, C.origin]
  have cp : Closed A P := by
    apply finiteClosed (P := P) (Or.inl Q.zero_eq)
    intro x y hx hy
    change Q.proj (A.add x y) = Q.B.zero ∨ Q.proj (A.add x y) = u
    rw [Q.add_eq]
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
    · exact Or.inl (Q.B.zero_add _)
    · exact Or.inr (Q.B.zero_add _)
    · exact Or.inr (Q.B.add_zero _)
    · exact Or.inl du
  have parts : ∀ a b c l : Fin 3, a ≠ b → a ≠ c → b ≠ c → l = a ∨ l = b ∨ l = c := by
    decide
  have projects {x : Fin A.order} (hx : H x) : P x := by
    refine complementSpan D k cp ?_ hx
    intro l ne
    rcases parts i j k l ij ik jk with e | e | e
    · subst l
      exact Or.inl ((Q.kernel _).mp CyclicMember.generator)
    · subst l
      exact Or.inr rfl
    · exact False.elim (ne e)
  have outside : ¬ H (D.dir k) := by
    intro h
    rcases projects h with e | e
    · have eq : C.elem 1 = C.elem 0 := ck.trans (e.trans C.origin.symm)
      exact (by decide : (1 : Fin 4) ≠ 0) (C.bijective.1 _ _ eq)
    · have eq : C.elem 1 = C.elem 2 := ck.trans (e.trans cj.symm)
      exact (by decide : (1 : Fin 4) ≠ 2) (C.bijective.1 _ _ eq)
  have cl : Closed A H := complementClosed A S (D.dir k)
  have ker {x} (hx : CyclicMember A (D.dir i) x) : H x := by
    induction hx with
    | zero => exact cl.zero
    | generator => exact horizontalDirection D ik
    | plus _ _ ih il => exact cl.plus ih il
    | minus _ ih => exact cl.minus ih
  have lift {x y : Fin A.order} (hx : H x) (eq : Q.proj x = Q.proj y) : H y := by
    obtain ⟨z, hz, ez⟩ := (Q.same x y).mp eq
    exact ez ▸ cl.plus hx (ker hz)
  have sq : Q.proj (A.add (D.dir k) (D.dir k)) = C.elem (op 1 1) := by
    rw [Q.add_eq, ← ck, C.plus]
  have double : H (A.add (D.dir k) (D.dir k)) := by
    rcases one with e | e
    · rw [e] at sq
      exact lift cl.zero ((Q.zero_eq.trans C.origin.symm).trans sq.symm)
    · rw [e] at sq
      exact lift (horizontalDirection D jk) (cj.symm.trans sq.symm)
  refine ⟨outside, fun L => ?_⟩
  have lower := L.proper outside
  have div : L.d ∣ 2 := (L.mem_multiple 2).mp (by
    simpa only [multiple, A.zero_add] using double)
  have upper := Nat.le_of_dvd (by decide : 0 < 2) div
  omega

theorem baselineOrProperLayers (base : ZeroInvBaselines) (A : FinAbelianGroup)
    (S : SixRegCayley A) (hinv : ∀ r : Fin 6, ¬ A.IsInvolution (S.gens r)) :
    HasThreeHamiltonDecomp A S ∨
      ∃ (D : Directions A S) (s : Fin 3) (L : LayerChart A S (D.dir s)),
        Residual D ∧ 2 ≤ L.d ∧
        ¬ ∃ xs : Fin 16 → Fin A.order,
          ∀ x, ComplementMember A S (D.dir s) x → ∃ t, xs t = x := by
  classical
  rcases baseline_or_residual base A S hinv with hbase | ⟨D, residual⟩
  · exact Or.inl hbase
  have takeLayer (s : Fin 3) (out : ¬ ComplementMember A S (D.dir s) (D.dir s)) :
      HasThreeHamiltonDecomp A S ∨
        ∃ (D : Directions A S) (s : Fin 3) (L : LayerChart A S (D.dir s)),
          Residual D ∧ 2 ≤ L.d ∧
          ¬ ∃ xs : Fin 16 → Fin A.order,
            ∀ x, ComplementMember A S (D.dir s) x → ∃ t, xs t = x := by
    by_cases small : ∃ xs : Fin 16 → Fin A.order,
        ∀ x, ComplementMember A S (D.dir s) x → ∃ t, xs t = x
    · obtain ⟨r, er⟩ := D.named s
      have nz : D.dir s ≠ A.zero := er ▸ S.gens_ne_zero r
      exact Or.inl (base.smallQuartic A S _ (D.named s) (fun e => D.free s ⟨nz, e⟩) small)
    · obtain ⟨L⟩ := layersExist A S (D.dir s)
      exact Or.inr ⟨D, s, L, residual, L.proper out, small⟩
  obtain ⟨i, j, k, ij, ik, jk, shape⟩ := residual.2
  let Q := quotient A (D.dir i)
  change QuotientShape Q.B (Q.proj (D.dir j)) (Q.proj (D.dir k)) at shape
  by_cases inside : ComplementMember A S (D.dir i) (D.dir i)
  · cases shape with
    | cyclicTwo C =>
      exact Or.inl (base.indexTwo A S D i
        ⟨(tbFinSize C.elem C.bijective).symm, complementTotal inside⟩)
    | cyclicFour C cj ck =>
      exact takeLayer k (orderFourRelabel D ij ik jk Q C cj ck rfl (Or.inr rfl)).1
    | klein C cj ck =>
      exact takeLayer k (orderFourRelabel D ij ik jk Q C cj ck rfl (Or.inl rfl)).1
  · exact takeLayer i inside

section LayerSquares

variable {n : Nat} {adj : Fin n → Fin n → Prop} {F : Factors adj} {I : Type}

private theorem borderLayer (lab : Fin n → I) (q : Square F) {i : I}
    (loc : lab q.a = i ∧ lab q.b = i ∧ lab q.c = i ∧ lab q.d = i)
    {x y : Fin n} (e : q.border x y) : lab x = i ∧ lab y = i := by
  unfold Square.border at e
  grind

noncomputable def switchLayers (lab : Fin n → I) (faces : I → Square F)
    (loc : ∀ i, lab (faces i).a = i ∧ lab (faces i).b = i ∧
      lab (faces i).c = i ∧ lab (faces i).d = i) : Factors adj where
  edge := fun k x y => (faces (lab x)).after k x y
  regular := fun k => {
    symm := by
      intro x y e
      by_cases eq : lab x = lab y
      · have rev := ((faces (lab x)).flip.regular k).symm e
        rw [← eq]; exact rev
      · have away : ¬ (faces (lab x)).border x y := fun h =>
          eq (borderLayer lab _ (loc _) h).2.symm
        have backAway : ¬ (faces (lab y)).border y x := fun h =>
          eq (borderLayer lab _ (loc _) h).2
        exact ((faces (lab y)).offBorder backAway).mpr
          ((F.regular k).symm (((faces (lab x)).offBorder away).mp e))
    loopless := fun x => ((faces (lab x)).flip.regular k).loopless x
    degree := fun x => ((faces (lab x)).flip.regular k).degree x }
  allowed := fun {k x y} e => (faces (lab x)).flip.allowed (c := k) (x := x) (y := y) e
  cover := fun {x y} e => (faces (lab x)).flip.cover (x := x) (y := y) e
  unique := fun {j k x y} e f => (faces (lab x)).flip.unique (x := x) (y := y)
    (c := j) (k := k) e f

end LayerSquares

section Columns

variable {A : FinAbelianGroup} {S : SixRegCayley A}

private def faceAt (D : Directions A S) {a b c : Fin 3} (bc : b ≠ c)
    (L : LayerChart A S (D.dir a)) (origin : Fin L.d → HLabel A S (D.dir a)) (i : Fin L.d) :
    Square (initial D) :=
  directionSquare D b c bc (embedLayer (origin i, i))

noncomputable def horizontalSquares (D : Directions A S) {a b c : Fin 3}
    (ba : b ≠ a) (ca : c ≠ a) (bc : b ≠ c) (L : LayerChart A S (D.dir a))
    (origin : Fin L.d → HLabel A S (D.dir a)) : Factors (CayleyAdj A S.gens) := by
  apply switchLayers L.layer (faceAt D bc L origin)
  intro i
  let v := embedLayer (origin i, i)
  have lo : L.layer v = i := L.layer_embed _ _
  have hb := L.horizontal (horizontalDirection D ba)
  have hc := L.horizontal (horizontalDirection D ca)
  exact ⟨lo, (hb v).trans lo, (hc (A.add v (D.dir b))).trans ((hb v).trans lo), (hc v).trans lo⟩

theorem sharedHorizontal (D : Directions A S) {a b c : Fin 3}
    (ba : b ≠ a) (ca : c ≠ a) (bc : b ≠ c) (L : LayerChart A S (D.dir a))
    (origin : Fin L.d → HLabel A S (D.dir a)) (g : HLabel A S (D.dir a)) (i : Fin L.d)
    (placement : g.val = (origin i).val ∨ g.val = A.add (origin i).val (D.dir b)) :
    (horizontalSquares D ba ca bc L origin).edge b
      (embedLayer (g, i)) (A.add (embedLayer (g, i)) (D.dir c)) := by
  let q := faceAt D bc L origin i
  change (faceAt D bc L origin (L.layer (embedLayer (g, i)))).after b _ _
  rw [L.layer_embed]
  rcases placement with hit | hit
  · have low : embedLayer (g, i) = q.a :=
      congrArg (fun x => layerVertex A (D.dir a) x i.val) hit
    have h := q.transfer (x := q.a) (y := q.d)
      (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩) (((initial D).regular q.blue).symm q.da)
    rw [low]; exact h
  · have low : embedLayer (g, i) = q.b := by
      change A.add g.val (multiple A (D.dir a) i.val) =
        A.add (A.add (origin i).val (multiple A (D.dir a) i.val)) (D.dir b)
      rw [hit]
      ac_rfl
    have h := q.transfer (x := q.b) (y := q.c)
      (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩) q.bc
    rw [low]; exact h

def columnSquare {F : Factors (CayleyAdj A S.gens)} (b a : Fin 3) (ba : b ≠ a)
    (u v U V : Fin A.order)
    (lower : F.edge b u v) (upper : F.edge b U V)
    (leftSide : F.edge a u U) (rightSide : F.edge a v V) : Square F :=
  ⟨b, a, ba, u, v, V, U, lower, rightSide, (F.regular _).symm upper, (F.regular _).symm leftSide⟩

theorem transferredColumn (D : Directions A S) {a b c : Fin 3}
    (ba : b ≠ a) (ca : c ≠ a) (bc : b ≠ c) (L : LayerChart A S (D.dir a))
    (origin : Fin L.d → HLabel A S (D.dir a)) (g : HLabel A S (D.dir a))
    (i : Fin L.d) (hi : i.val + 1 < L.d)
    (placement : ∀ j : Fin L.d, j.val = i.val ∨ j.val = i.val + 1 →
      g.val = (origin j).val ∨ g.val = A.add (origin j).val (D.dir b)) :
    let F := horizontalSquares D ba ca bc L origin
    let x := embedLayer (g, i)
    let y := A.add x (D.dir c)
    ∃ q : Square F, q.red = b ∧ q.blue = a ∧ q.a = x ∧ q.b = y ∧
      q.c = A.add y (D.dir a) ∧ q.d = A.add x (D.dir a) := by
  dsimp only
  let F := horizontalSquares D ba ca bc L origin
  let j : Fin L.d := ⟨i.val + 1, hi⟩
  let x := embedLayer (g, i)
  let y := A.add x (D.dir c)
  have lo := sharedHorizontal D ba ca bc L origin g i (placement i (Or.inl rfl))
  have upper := sharedHorizontal D ba ca bc L origin g j (placement j (Or.inr rfl))
  have ex : A.add x (D.dir a) = embedLayer (g, j) := L.forward g i hi
  have ey : A.add y (D.dir a) = A.add (embedLayer (g, j)) (D.dir c) := by
    rw [← ex]
    dsimp only [y]
    ac_rfl
  have vert (v : Fin A.order) : F.edge a v (A.add v (D.dir a)) := by
    let q := faceAt D bc L origin (L.layer v)
    change q.after a v (A.add v (D.dir a))
    exact (q.otherColour (k := a) ba.symm ca.symm _ _).mpr (Or.inl rfl)
  have top : F.edge b (A.add x (D.dir a)) (A.add y (D.dir a)) := by
    rw [ex, ey]
    exact upper
  exact ⟨columnSquare (A := A) (S := S) (F := F) b a ba x y _ _ lo top (vert x) (vert y),
    rfl, rfl, rfl, rfl, rfl, rfl⟩

def kleinOrigins (D : Directions A S) {a b : Fin 3} (ba : b ≠ a)
    (L : LayerChart A S (D.dir a)) (i : Fin L.d) : HLabel A S (D.dir a) :=
  if i.val = 0 then ⟨A.zero, .zero⟩ else ⟨D.dir b, horizontalDirection D ba⟩

theorem kleinFinishBeforeStrip (D : Directions A S) {a b c : Fin 3}
    (ba : b ≠ a) (ca : c ≠ a) (bc : b ≠ c) (L : LayerChart A S (D.dir a))
    (hd : 2 ≤ L.d) :
    let F := horizontalSquares D ba ca bc L (kleinOrigins D ba L)
    let v := A.add (D.dir b) (D.dir c)
    ∃ q : Square F, q.red = b ∧ q.blue = a ∧ q.a = D.dir b ∧ q.b = v ∧
      q.c = A.add v (D.dir a) ∧ q.d = A.add (D.dir b) (D.dir a) := by
  let g : HLabel A S (D.dir a) := ⟨D.dir b, horizontalDirection D ba⟩
  let o : Fin L.d := ⟨0, by omega⟩
  have placed (j : Fin L.d) : g.val = (kleinOrigins D ba L j).val ∨
      g.val = A.add (kleinOrigins D ba L j).val (D.dir b) := by
    by_cases zero : j.val = 0
    · exact Or.inr (by simp only [g, kleinOrigins, ite_eq_left zero, A.zero_add])
    · exact Or.inl (by simp only [g, kleinOrigins, ite_eq_right zero])
  have ans := transferredColumn D ba ca bc L (kleinOrigins D ba L) g o
    (by change 0 + 1 < L.d; omega) (fun j _ => placed j)
  simpa only [embedLayer, layerVertex, g, o, multiple, A.add_zero] using ans

end Columns

theorem insidePathsDisjoint {A : FinAbelianGroup} {a b c : Fin A.order}
    (Q : DirectionQuotient A a) (bout : ¬ CyclicMember A a b) (cin : CyclicMember A a c)
    {r : Nat} (hr : 9 ≤ r) (U : Fin r → Fin A.order) (inj : Function.Injective U)
    (ker : ∀ i, CyclicMember A a (U i)) :
    ∃ i, let v := U i
         let G := [A.add v (A.neg c), v, A.add v c]
         (∀ z ∈ G, z ≠ A.zero ∧ z ≠ A.add b b) ∧
         ∀ z ∈ G, z ∉ [A.add b b, b, A.add b c] := by
  obtain ⟨i, hv, hm, hp⟩ := inside_strip_centre A hr U inj b c
  let v := U i
  let G := [A.add v (A.neg c), v, A.add v c]
  have eb : Q.proj b ≠ Q.B.zero := fun e => bout ((Q.kernel b).mpr e)
  have ec := (Q.kernel c).mp cin
  have ebc : Q.proj (A.add b c) = Q.proj b := by rw [Q.add_eq, ec, Q.B.add_zero]
  have misses (z : Fin A.order) (hz : z ∈ G) : z ≠ A.zero ∧ z ≠ A.add b b := by
    rcases (show z = A.add v (A.neg c) ∨ z = v ∨ z = A.add v c by simpa [G] using hz) with
      rfl | rfl | rfl
    · exact hm
    · exact hv
    · exact hp
  have proj (z : Fin A.order) (hz : z ∈ G) : Q.proj z = Q.B.zero := by
    apply (Q.kernel _).mp
    rcases (show z = A.add v (A.neg c) ∨ z = v ∨ z = A.add v c by simpa [G] using hz) with
      rfl | rfl | rfl
    · exact .plus (ker i) (.minus cin)
    · exact ker i
    · exact .plus (ker i) cin
  refine ⟨i, misses, ?_⟩
  intro z hz occupied
  rcases (show z = A.add b b ∨ z = b ∨ z = A.add b c by simpa using occupied) with e | e | e
  · exact (misses z hz).2 e
  · exact eb ((congrArg Q.proj e.symm).trans (proj z hz))
  · exact eb (ebc.symm.trans ((congrArg Q.proj e.symm).trans (proj z hz)))

theorem kleinStripTails {A : FinAbelianGroup} {a b c : Fin A.order}
    (Q : DirectionQuotient A a) (C : QuotientChart Q.B tbXor)
    (eb : Q.proj b = C.elem 1) (ec : Q.proj c = C.elem 2)
    {r : Nat} (hr : 5 ≤ r) (U : Fin r → Fin A.order) (inj : Function.Injective U)
    (ker : ∀ i, CyclicMember A a (U i)) :
    ∃ i, let x := U i
         let y := A.add x b
         let z := A.add x (A.add b b)
         let v := A.add z c
         let w := A.add z (A.add c c)
         (∀ h ∈ [x, y], h ≠ A.zero ∧ h ≠ c ∧ h ≠ b ∧ h ≠ A.add b c) ∧
         (∀ h ∈ [z, v], h ≠ A.zero ∧ h ≠ b ∧ h ≠ A.add b b) ∧
         (∀ h ∈ [x, y, z, v, w], h ≠ b ∧ h ≠ A.add b c) ∧
         w ≠ A.zero ∧ w ≠ A.add b b := by
  obtain ⟨i, h0, hb, hc, hbc⟩ := klein_strip_origin A hr U inj b c
  let x := U i
  let y := A.add x b
  let z := A.add x (A.add b b)
  let v := A.add z c
  let w := A.add z (A.add c c)
  have e0 : Q.proj A.zero = C.elem 0 := Q.zero_eq.trans C.origin.symm
  have ex : Q.proj x = C.elem 0 := ((Q.kernel _).mp (ker i)).trans C.origin.symm
  have edb : Q.proj (A.add b b) = C.elem 0 := by rw [Q.add_eq, eb, C.plus]; exact congrArg C.elem (by decide)
  have edc : Q.proj (A.add c c) = C.elem 0 := by rw [Q.add_eq, ec, C.plus]; exact congrArg C.elem (by decide)
  have ebc : Q.proj (A.add b c) = C.elem 3 := by rw [Q.add_eq, eb, ec, C.plus]; exact congrArg C.elem (by decide)
  have ey : Q.proj y = C.elem 1 := by
    change Q.proj (A.add x b) = _
    rw [Q.add_eq, ex, eb, C.plus]; exact congrArg C.elem (by decide)
  have ez : Q.proj z = C.elem 0 := by
    change Q.proj (A.add x (A.add b b)) = _
    rw [Q.add_eq, ex, edb, C.plus]; exact congrArg C.elem (by decide)
  have ev : Q.proj v = C.elem 2 := by
    change Q.proj (A.add z c) = _
    rw [Q.add_eq, ez, ec, C.plus]; exact congrArg C.elem (by decide)
  have ew : Q.proj w = C.elem 0 := by
    change Q.proj (A.add z (A.add c c)) = _
    rw [Q.add_eq, ez, edc, C.plus]; exact congrArg C.elem (by decide)
  have diff {u v : Fin A.order} {j k : Fin 4} (pu : Q.proj u = C.elem j)
      (pv : Q.proj v = C.elem k) (jk : j ≠ k) : u ≠ v := fun e =>
    jk (C.bijective.1 _ _ (pu.symm.trans ((congrArg Q.proj e).trans pv)))
  have nz {t : Fin A.order} (ne : x ≠ A.neg t) : A.add x t ≠ A.zero := fun e =>
    ne (A.add_right_cancel (e.trans (A.add_left_neg t).symm))
  have cancel {t : Fin A.order} (e : A.add x t = t) : False :=
    h0 (A.add_right_cancel (e.trans (A.zero_add t).symm))
  have w0 : w ≠ A.zero := by
    change A.add (A.add x (A.add b b)) (A.add c c) ≠ A.zero
    rw [A.add_assoc]
    exact nz hbc
  have wbb : w ≠ A.add b b := by
    intro h
    have e : A.add (A.add x (A.add c c)) (A.add b b) = A.add A.zero (A.add b b) := by
      rw [A.zero_add]
      calc
        A.add (A.add x (A.add c c)) (A.add b b) = w := by dsimp only [w, z]; ac_rfl
        _ = _ := h
    exact nz hc (A.add_right_cancel e)
  refine ⟨i, ?_, ?_, ?_, w0, wbb⟩
  · intro h hh
    rcases (show h = x ∨ h = y by simpa using hh) with rfl | rfl
    · exact ⟨h0, diff ex ec (by decide), diff ex eb (by decide), diff ex ebc (by decide)⟩
    · exact ⟨diff ey e0 (by decide), diff ey ec (by decide), cancel, diff ey ebc (by decide)⟩
  · intro h hh
    rcases (show h = z ∨ h = v by simpa using hh) with rfl | rfl
    · exact ⟨nz hb, diff ez eb (by decide), cancel⟩
    · exact ⟨diff ev e0 (by decide), diff ev eb (by decide), diff ev edb (by decide)⟩
  · intro h hh
    rcases (show h = x ∨ h = y ∨ h = z ∨ h = v ∨ h = w by simpa using hh) with
      rfl | rfl | rfl | rfl | rfl
    · exact ⟨diff ex eb (by decide), diff ex ebc (by decide)⟩
    · exact ⟨cancel, diff ey ebc (by decide)⟩
    · exact ⟨diff ez eb (by decide), diff ez ebc (by decide)⟩
    · exact ⟨diff ev eb (by decide), diff ev ebc (by decide)⟩
    · exact ⟨diff ew eb (by decide), diff ew ebc (by decide)⟩

namespace Vertical

inductive Label (P O : Type) (width : P → Nat) where
  | path (p : P) (s : Fin (width p + 1))
  | off (o : O)

abbrev Vertex (P O : Type) (width : P → Nat) (d : Nat) :=
  Fin d × Label P O width

inductive Interior {P O : Type} (width : P → Nat) (d : Nat) :
    Vertex P O width d → Vertex P O width d → Prop where
  | path (p : P) (i j : Fin d) (u v : Fin (width p + 1)) :
      Strip.Arc d (width p) (i.val, u.val) (j.val, v.val) →
      Interior width d (i, .path p u) (j, .path p v)
  | straight (o : O) (i j : Fin d) : i.val + 1 = j.val →
      Interior width d (i, .off o) (j, .off o)

def piece {P O : Type} {width : P → Nat} {d : Nat} (x : Vertex P O width d) :
    Sum (P × Strip.Component) O :=
  match x.2 with
  | .path p u => .inl (p, Strip.component d (width p) (x.1.val, u.val))
  | .off o => .inr o

private theorem limits {d w : Nat} {x y : Nat × Nat} (a : Strip.Arc d w x y) :
    x.1 < d ∧ x.2 < w + 1 ∧ y.1 < d ∧ y.2 < w + 1 := by
  cases a with
  | lower hi hs =>
    have hk := hs.1
    dsimp only
    omega
  | upper hi hs =>
    have hk := hs.1
    dsimp only
    omega
  | straight hi hj _ =>
    dsimp only
    omega

private theorem pathLift {P O : Type} {width : P → Nat} {d : Nat}
    (hd : 2 ≤ d) (p : P) {i j : Fin d} {s t : Fin (width p + 1)}
    (w : Walk (Strip.Arc d (width p)) (i.val, s.val) (j.val, t.val)) :
    Walk (Interior (O := O) width d) (i, .path p s) (j, .path p t) := by
  let lift (x : Nat × Nat) : Vertex P O width d :=
    (⟨x.1 % d, Nat.mod_lt _ (by omega)⟩,
      .path p ⟨x.2 % (width p + 1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩)
  have edge {x y} (h : Strip.Arc d (width p) x y) :
      Walk (Interior width d) (lift x) (lift y) := by
    obtain ⟨hx, hs, hy, ht⟩ := limits h
    apply Walk.edge
    apply Interior.path
    change Strip.Arc d (width p) (x.1 % d, x.2 % (width p + 1))
      (y.1 % d, y.2 % (width p + 1))
    simpa only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hy,
      Nat.mod_eq_of_lt ht] using h
  simpa only [lift, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt,
    Nat.mod_eq_of_lt s.isLt, Nat.mod_eq_of_lt t.isLt] using mapWalk lift edge w

private theorem offLift {P O : Type} {width : P → Nat} {d : Nat}
    (hd : 2 ≤ d) (o : O) (i j : Fin d) :
    Walk (Interior width d) (i, .off o) (j, .off o) := by
  let R (a b : Nat × O) := a.1 + 1 = b.1 ∧ b.1 < d ∧ a.2 = b.2
  have straight : Walk R (i.val, o) (j.val, o) :=
    (Strip.straight_off_path i.isLt j.isLt o o).mpr rfl
  let lift (v : Nat × O) : Vertex P O width d :=
    (⟨v.1 % d, Nat.mod_lt _ (by omega)⟩, .off v.2)
  have edge {x y} (e : R x y) : Walk (Interior width d) (lift x) (lift y) := by
    obtain ⟨k, a⟩ := x
    obtain ⟨l, b⟩ := y
    obtain ⟨hs, hl, eq⟩ := e
    change a = b at eq
    subst b
    change k + 1 = l at hs
    change l < d at hl
    have hk : k < d := by omega
    apply Walk.edge
    apply Interior.straight
    change k % d + 1 = l % d
    simpa only [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] using hs
  simpa only [lift, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using mapWalk lift edge straight

theorem insidePieces {P O : Type} {width : P → Nat} {d : Nat} (hd : 2 ≤ d)
    (even : ∀ p, width p % 2 = 0) (x y : Vertex P O width d) :
    Walk (Interior width d) x y ↔ piece x = piece y := by
  constructor
  · intro w
    induction w with
    | stay => rfl
    | edge h =>
      cases h with
      | path p i j s t h =>
        have same := (Strip.boundary_pairing hd (even p) i.isLt (Nat.le_of_lt_succ s.isLt)
          j.isLt (Nat.le_of_lt_succ t.isLt)).mp (Walk.edge h)
        exact congrArg (fun c => Sum.inl (p, c)) same
      | straight => rfl
    | back _ ih => exact ih.symm
    | join _ _ ih ik => exact ih.trans ik
  · obtain ⟨i, a⟩ := x
    obtain ⟨j, b⟩ := y
    cases a with
    | path p s =>
      cases b with
      | off o =>
        intro h
        cases h
      | path q t =>
        intro h
        have eq := Sum.inl.inj h
        have pq : p = q := congrArg Prod.fst eq
        subst q
        apply pathLift hd p
        exact (Strip.boundary_pairing hd (even p) i.isLt (Nat.le_of_lt_succ s.isLt)
          j.isLt (Nat.le_of_lt_succ t.isLt)).mpr (congrArg Prod.snd eq)
    | off o =>
      cases b with
      | path q t =>
        intro h
        cases h
      | off u =>
        intro h
        have eq : o = u := Sum.inr.inj h
        subst u
        exact offLift hd o i j

abbrev Used (P O : Type) (width : P → Nat) (d : Nat) :=
  {k : Sum (P × Strip.Component) O // ∃ v : Vertex P O width d, piece v = k}

def index {P O : Type} {width : P → Nat} {d : Nat} (v : Vertex P O width d) :
    Used P O width d := ⟨piece v, v, rfl⟩

def wrapEdge {P O : Type} {width : P → Nat} {d : Nat}
    (twist : Label P O width → Label P O width) (x y : Vertex P O width d) : Prop :=
  x.1.val + 1 = d ∧ y.1.val = 0 ∧ twist x.2 = y.2

theorem wrappedPieces {P O : Type} {width : P → Nat} {d : Nat} (hd : 2 ≤ d)
    (even : ∀ p, width p % 2 = 0) (twist : Label P O width → Label P O width)
    (x y : Vertex P O width d) :
    Walk (fun u v => Interior width d u v ∨ wrapEdge twist u v) x y ↔
      Walk (fun k l : Used P O width d =>
        ∃ u v, index u = k ∧ index v = l ∧ wrapEdge twist u v) (index x) (index y) := by
  refine restore_edges index ?_ (Interior width d) (wrapEdge twist) ?_ x y
  · rintro ⟨k, v, eq⟩
    exact ⟨v, Subtype.ext eq⟩
  · intro u v
    exact (insidePieces hd even u v).trans ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩

private def rotation (up : Bool) (i : Fin 3) : Fin 3 :=
  if up then i + 1 else i + 2

noncomputable def markOrder (p g t : Nat) : Bool := by
  classical
  exact decide (cyclicOrder p g t)

theorem chooseConnectedPorts {r δ : Nat} (hr : 9 ≤ r) (lo : 2 ≤ δ) (hi : δ + 2 ≤ r)
    (bad : Nat → List Nat) (few : ∀ g, (bad g).length ≤ 3) :
    ∃ g p, g < r ∧ p < r ∧ p ∉ bad g ∧
      ((0 < g ∧ g < δ ∧ δ < p) ∨ (0 < p ∧ p < δ ∧ δ < g)) ∧
      ∀ v w : Strip.Port, Walk (fun x y =>
        Strip.capStep (rotation (markOrder p g 0)) (rotation (!(markOrder p g δ))) x = y) v w := by
  classical
  obtain ⟨g, p, hg, hp, clean, arcs, opp⟩ := choose_opposite_marks hr lo hi bad few
  have eq : (!(markOrder p g δ)) = markOrder p g 0 := by
    by_cases o : cyclicOrder p g 0
    · have no := opp.mp o
      simp [markOrder, o, no]
    · have yes : cyclicOrder p g δ := Classical.byContradiction (fun no => o (opp.mpr no))
      simp [markOrder, o, yes]
  refine ⟨g, p, hg, hp, clean, arcs, ?_⟩
  rw [eq]
  let b := markOrder p g 0
  apply Strip.opposite_cap_orders
  · change ∀ i : Fin 3, rotation b (rotation b (rotation b i)) = i
    cases b <;> decide
  · change ∀ i j : Fin 3, j = i ∨ j = rotation b i ∨ j = rotation b (rotation b i)
    cases b <;> decide

private theorem intervalWalk {r : Nat} {E : Fin r → Fin r → Prop} (l h : Fin r)
    (le : l.val ≤ h.val)
    (step : ∀ (j : Fin r), l.val ≤ j.val → j.val < h.val → E j (cycNext j.pos j)) :
    Walk E l h := by
  have go : ∀ k (hk : l.val + k ≤ h.val),
      Walk E l (⟨l.val + k, Nat.lt_of_le_of_lt hk h.isLt⟩ : Fin r) := by
    intro k
    induction k with
    | zero => exact fun _ => .stay _
    | succ k ih =>
      intro hk
      have ht := h.isLt
      let j : Fin r := ⟨l.val + k, by omega⟩
      have ij : l.val ≤ j.val := by change l.val ≤ l.val + k; omega
      have jh : j.val < h.val := by change l.val + k < h.val; omega
      have e := step j ij jh
      have idx : cycNext j.pos j = ⟨l.val + (k + 1), Nat.lt_of_le_of_lt hk ht⟩ := by
        apply Fin.ext
        change (l.val + k + 1) % r = l.val + (k + 1)
        exact Nat.mod_eq_of_lt (by omega)
      exact .join (ih (by omega)) (.edge (idx ▸ e))
  have eq : l.val + (h.val - l.val) = h.val := by omega
  simpa only [eq] using go (h.val - l.val) (by omega)

def twoReturn {r : Nat} (L : Fin r) (i : Fin r) : Fin r :=
  cycNext i.pos (if i.val = 0 then L else if i = L then ⟨0, i.pos⟩ else i)

theorem twoReturnComponents {r : Nat} (L : Fin r) (hL : 0 < L.val) (x y : Fin r) :
    Walk (fun i j => twoReturn L i = j) x y ↔
      ((0 < x.val ∧ x.val ≤ L.val) ↔ (0 < y.val ∧ y.val ≤ L.val)) := by
  let E (i j : Fin r) := twoReturn L i = j
  let P (i : Fin r) := 0 < i.val ∧ i.val ≤ L.val
  have bound := L.isLt
  let z : Fin r := ⟨0, by omega⟩
  let s : Fin r := ⟨1, by omega⟩
  have ordinary {i : Fin r} (nonzero : i.val ≠ 0) (away : i.val ≠ L.val) :
      twoReturn L i = cycNext i.pos i := by
    have ne : i ≠ L := fun e => away (congrArg Fin.val e)
    simp only [twoReturn, ite_eq_right nonzero, ite_eq_right ne]
  have stable {i j : Fin r} (edge : E i j) : P i ↔ P j := by
    change twoReturn L i = j at edge
    subst j
    have hi := i.isLt
    change (0 < i.val ∧ i.val ≤ L.val) ↔
      (0 < (twoReturn L i).val ∧ (twoReturn L i).val ≤ L.val)
    by_cases iz : i.val = 0
    · have eq : twoReturn L i = cycNext i.pos L := by rw [twoReturn, ite_eq_left iz]
      rw [eq, nextVal, iz]
      split <;> omega
    by_cases il : i = L
    · subst i
      have nz : L.val ≠ 0 := by omega
      have eq : twoReturn L L = cycNext L.pos (⟨0, L.pos⟩ : Fin r) := by
        rw [twoReturn, ite_eq_right nz, ite_eq_left rfl]
      rw [eq, nextVal]
      change (0 < L.val ∧ L.val ≤ L.val) ↔ (0 < (if 0 + 1 < r then 0 + 1 else 0) ∧ (if 0 + 1 < r then 0 + 1 else 0) ≤ L.val)
      rw [ite_eq_left (show 0 + 1 < r by omega)]
      omega
    · have val : i.val ≠ L.val := fun e => il (Fin.ext e)
      rw [ordinary iz val, nextVal]
      split <;> omega
  have firstBlock (i : Fin r) (hi : P i) : Walk E s i := by
    have lo : 1 ≤ i.val := hi.1
    apply intervalWalk s i lo
    intro j pre before
    apply ordinary
    · change 1 ≤ j.val at pre
      omega
    · have h := hi.2
      omega
  have secondBlock (i : Fin r) (large : L.val < i.val) : Walk E z i := by
    let t : Fin r := ⟨L.val + 1, by have := i.isLt; omega⟩
    have firstEdge : E z t := by
      change twoReturn L z = t
      apply Fin.ext
      have h0 : z.val = 0 := rfl
      rw [twoReturn, ite_eq_left h0, nextVal, ite_eq_left (show L.val + 1 < r by have := i.isLt; omega)]
    apply Walk.join (.edge firstEdge)
    apply intervalWalk t i (by change L.val + 1 ≤ i.val; omega)
    intro j pre _
    change L.val + 1 ≤ j.val at pre
    exact ordinary (by omega) (by omega)
  have other (i : Fin r) (hi : ¬ P i) : Walk E z i := by
    by_cases iz : i.val = 0
    · have e : z = i := Fin.ext iz.symm
      exact e ▸ (Walk.stay (E := E) z)
    · apply secondBlock i
      change ¬ (0 < i.val ∧ i.val ≤ L.val) at hi
      omega
  constructor
  · exact walkInvariant (P := P) stable
  · intro h
    by_cases hx : P x
    · exact .join (.back (firstBlock x hx)) (firstBlock y (h.mp hx))
    · exact .join (.back (other x hx)) (other y (fun hy => hx (h.mpr hy)))

def threeReturn {r : Nat} (s L i : Fin r) : Fin r :=
  cycNext i.pos (if i.val = 0 then s else if i = s then L
    else if i = L then ⟨0, i.pos⟩ else i)

theorem threeReturnConnected {r : Nat} (s L : Fin r) (hs : 0 < s.val) (sl : s.val < L.val)
    (x y : Fin r) : Walk (fun i j => threeReturn s L i = j) x y := by
  let E (u v : Fin r) := threeReturn s L u = v
  have bound := L.isLt
  let z : Fin r := ⟨0, by omega⟩
  let one : Fin r := ⟨1, by omega⟩
  let t : Fin r := ⟨s.val + 1, by omega⟩
  have ordinary {i : Fin r} (iz : i.val ≠ 0) (isv : i.val ≠ s.val) (il : i.val ≠ L.val) :
      E i (cycNext i.pos i) := by
    have h₁ : i ≠ s := fun e => isv (congrArg Fin.val e)
    have h₂ : i ≠ L := fun e => il (congrArg Fin.val e)
    simp only [E, threeReturn, ite_eq_right iz, ite_eq_right h₁, ite_eq_right h₂]
  have zt : E z t := by
    apply Fin.ext
    have h0 : z.val = 0 := rfl
    rw [threeReturn, ite_eq_left h0, nextVal, ite_eq_left (show s.val + 1 < r by omega)]
  have tl (i : Fin r) (si : s.val < i.val) (il : i.val ≤ L.val) : Walk E t i := by
    apply intervalWalk t i (by change s.val + 1 ≤ i.val; omega)
    intro j lower upper
    change s.val + 1 ≤ j.val at lower
    exact ordinary (by omega) (by omega) (by omega)
  have zl : Walk E z L := .join (.edge zt) (tl L sl (Nat.le_refl _))
  have lz : L.val ≠ 0 := by omega
  have ls : L ≠ s := fun e => (Nat.ne_of_lt sl) (congrArg Fin.val e.symm)
  have l1 : E L one := by
    apply Fin.ext
    rw [threeReturn, ite_eq_right lz, ite_eq_right ls, ite_eq_left rfl, nextVal]
    change (if 0 + 1 < r then 0 + 1 else 0) = 1
    rw [ite_eq_left (show 0 + 1 < r by omega)]
  have small (i : Fin r) (pos : 0 < i.val) (le : i.val ≤ s.val) : Walk E z i := by
    apply Walk.join (Walk.join zl (Walk.edge l1))
    apply intervalWalk one i pos
    intro j lower upper
    change 1 ≤ j.val at lower
    exact ordinary (by omega) (by omega) (by omega)
  have all (i : Fin r) : Walk E z i := by
    by_cases iz : i.val = 0
    · have e : z = i := Fin.ext iz.symm
      exact e ▸ (Walk.stay (E := E) z)
    by_cases a : i.val ≤ s.val
    · exact small i (by omega) a
    by_cases b : i.val ≤ L.val
    · exact .join (.edge zt) (tl i (by omega) b)
    let v : Fin r := ⟨L.val + 1, by have := i.isLt; omega⟩
    have sv : E s v := by
      apply Fin.ext
      have nz : s.val ≠ 0 := by omega
      rw [threeReturn, ite_eq_right nz, ite_eq_left rfl, nextVal,
        ite_eq_left (show L.val + 1 < r by have := i.isLt; omega)]
    apply Walk.join (Walk.join (small s hs (Nat.le_refl _)) (Walk.edge sv))
    apply intervalWalk v i (by change L.val + 1 ≤ i.val; omega)
    intro j lower _
    change L.val + 1 ≤ j.val at lower
    exact ordinary (by omega) (by omega) (by omega)
  exact .join (.back (all x)) (all y)

end Vertical

namespace BoundedPlacement

def inRange (r : Nat) : OddLayer.Label → Prop
  | .x k => k < r
  | .y k => k < r

def residue (r : Nat) : OddLayer.Label → OddLayer.Label
  | .x k => .x (k % r)
  | .y k => .y (k % r)

theorem residueFixed {r : Nat} {v : OddLayer.Label} (h : inRange r v) :
    residue r v = v := by
  cases v with
  | x k => exact congrArg OddLayer.Label.x (Nat.mod_eq_of_lt h)
  | y k => exact congrArg OddLayer.Label.y (Nat.mod_eq_of_lt h)

theorem placements {r s u P : Nat} (hr : 10 ≤ r)
    (hs : 2 ≤ s) (hu : 2 ≤ u) (sb : 2 * s < r) (ub : 2 * u < r)
    (hp : P < r) (relation : (2 * P) % r = s + u) :
    ∃ g e lo hi, OddLayer.Placement r s u P g e lo hi ∧
      inRange r g ∧ inRange r e ∧ inRange r lo ∧ inRange r hi := by
  by_cases small : 2 * P < r
  · rw [Nat.mod_eq_of_lt small] at relation
    refine ⟨_, _, _, _, OddLayer.lower_offset hr hs hu sb ub relation, ?_⟩
    change (r + 1 - P < r) ∧ 1 < r ∧ r + 1 - P < r ∧ r + 1 - P < r
    omega
  · have over : r ≤ 2 * P := by omega
    have lim : 2 * P - r < r := by omega
    rw [Nat.mod_eq_sub_mod over, Nat.mod_eq_of_lt lim] at relation
    have eq : 2 * P = r + s + u := by omega
    by_cases interior : P + 1 < r
    · refine ⟨_, _, _, _, OddLayer.upper_offset hr hs hu sb ub eq interior, ?_⟩
      change 1 < r ∧ P + 1 < r ∧ 1 < r ∧ 1 < r
      omega
    · have last : P + 1 = r := by omega
      refine ⟨_, _, _, _, OddLayer.reversed_endpoint hr hs hu sb ub eq last, ?_⟩
      change P < r ∧ u < r ∧ P < r ∧ P - s < r
      omega

theorem unrestrictedExample :
    OddLayer.Placement 10 2 2 2 (.y 11) (.x 3) (.x 11) (.y 11) ∧
    OddLayer.firstComponent 2 2 2 (residue 10 (.y 11)) ∧
    OddLayer.firstComponent 2 2 2 (residue 10 (.x 3)) := by
  constructor
  · constructor <;>
      simp only [OddLayer.addB, OddLayer.addC, OddLayer.keeps,
        OddLayer.offPath, OddLayer.firstComponent] <;> decide
  · change (0 < 1 ∧ 1 < 2) ∧ (0 < 3 ∧ 3 < 2 + 2)
    decide

end BoundedPlacement
end Closure
end ZeroInv
end AlspachSixReg
