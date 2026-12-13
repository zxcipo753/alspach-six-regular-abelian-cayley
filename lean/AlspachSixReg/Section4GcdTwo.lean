import AlspachSixReg.Section4ThreeSheet

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

/-!
On each horizontal coset, sum the change of a component indicator along
the original positive edges. An intercoset square contributes the same
change at both ends of its link. An intracoset square contributes twice
its change. These identities give the horizontal connectivity proofs.

In the nested case the intracoset square has its origin on the second
sheet. Its translate by b is in columns 2h through 3h-1 on the first
sheet.

Source inspection and finite checks were performed. Elaboration and
warning status await the Lean 4.35.0 Colab build.
-/

namespace AlspachSixReg

abbrev SectionFour.ClassicalInvFreeBaselines := AlspachSixReg.ClassicalInvFreeBaselines

namespace GcdTwo

open SectionFour
open ZeroInv (Directions Walk)
open ZeroInv.Closure (Factors)

variable {A : FinAbelianGroup} {S : SixRegCayley A}

local instance (A : FinAbelianGroup) : Std.Associative A.add := ⟨A.add_assoc⟩
local instance (A : FinAbelianGroup) : Std.Commutative A.add := ⟨A.add_comm⟩

private abbrev Full (g : Vertex A) := ∀ x, InDirection A g x

private theorem generatorExists (cyc : ZeroInv.CyclicGroup A) : ∃ g : Vertex A, Full g := by
  obtain ⟨g, hg⟩ := cyc
  refine ⟨g, fun x => ?_⟩
  induction hg x with
  | zero => exact directionZero A _
  | generator => exact directionSelf A _
  | plus _ _ ih jh => exact directionAdd ih jh
  | minus _ ih => exact directionNeg ih

private theorem scalarTest {g s : Vertex A} (hg : Full g) {d : Nat}
    (hd : DirectionIndex A s d) (k : Nat) :
    InDirection A s (multiple A g k) ↔ d ∣ k := by
  obtain ⟨C⟩ := cosetChartExists A s g (fun x =>
    ⟨A.zero, x, directionZero A s, hg x, (A.zero_add x).symm⟩)
  rw [← indexUnique C.index hd, ← cosetZero, ← C.same]
  constructor
  · intro e
    exact Nat.dvd_of_mod_eq_zero ((C.scalar k).symm.trans
      ((congrArg Fin.val e).symm.trans C.atZero))
  · intro h
    exact Fin.ext (C.atZero.trans ((Nat.mod_eq_zero_of_dvd h).symm.trans (C.scalar k).symm))

private theorem represented {s x : Vertex A} (h : InDirection A s x) :
    ∃ n, x = multiple A s n := by
  obtain ⟨m, ⟨pos, zero⟩, _⟩ := periodExists A s
  obtain ⟨i, e⟩ := (directionRepresentatives pos zero x).mp h
  exact ⟨i.val, e⟩

private theorem indexGens {g s : Vertex A} (hg : Full g) {d : Nat}
    (hd : DirectionIndex A s d) :
    InDirection A s (multiple A g d) ∧ InDirection A (multiple A g d) s := by
  refine ⟨(scalarTest hg hd d).mpr (Nat.dvd_refl d), ?_⟩
  obtain ⟨k, ek⟩ := represented (hg s)
  have hk := (scalarTest hg hd k).mp (by rw [← ek]; exact directionSelf A s)
  obtain ⟨t, ht⟩ := hk
  rw [ek, ht, ← multipleMul]
  exact directionMultiple (directionSelf A _) _

private def scaling (A : FinAbelianGroup) (k : Nat) : AddMap A A where
  toFun x := multiple A x k
  add x y := by
    induction k with
    | zero => exact (A.zero_add _).symm
    | succ k ih =>
      simp only [multiple, ih]
      ac_rfl

theorem multiple_mem_iff_index_dvd (cyc : ZeroInv.CyclicGroup A) {s u : Vertex A}
    {d e : Nat} (hs : DirectionIndex A s d) (hu : DirectionIndex A u e) (k : Nat) :
    InDirection A s (multiple A u k) ↔ d ∣ e * k := by
  obtain ⟨g, gen⟩ := generatorExists cyc
  obtain ⟨inU, ofU⟩ := indexGens gen hu
  let f := scaling A k
  have eu : InDirection A (multiple A u k) (multiple A (multiple A g e) k) :=
    f.mapDirection inU
  have ue : InDirection A (multiple A (multiple A g e) k) (multiple A u k) :=
    f.mapDirection ofU
  rw [multipleMul] at eu ue
  exact ⟨fun h => (scalarTest gen hs _).mp (directionTrans h eu),
    fun h => directionTrans ((scalarTest gen hs _).mpr h) ue⟩

theorem double_mem_iff_index_dvd (cyc : ZeroInv.CyclicGroup A) {s u : Vertex A}
    {d e : Nat} (hs : DirectionIndex A s d) (hu : DirectionIndex A u e) :
    InDirection A s (A.add u u) ↔ d ∣ 2 * e := by
  simpa only [multiple, A.zero_add, Nat.mul_comm e 2] using
    multiple_mem_iff_index_dvd cyc hs hu 2

private theorem containment (cyc : ZeroInv.CyclicGroup A) {s u : Vertex A}
    {d e : Nat} (hs : DirectionIndex A s d) (hu : DirectionIndex A u e) :
    InDirection A s u ↔ d ∣ e := by
  simpa only [multiple, A.zero_add, Nat.mul_one] using multiple_mem_iff_index_dvd cyc hs hu 1

private theorem diffSpan {s t x y : Vertex A} (hx : PairSpan A s t x)
    (hy : PairSpan A s t y) : PairSpan A s t (A.add x (A.neg y)) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hy
  exact pairSpanAdd hx ⟨_, _, directionNeg ha, directionNeg hb, A.neg_add a b⟩

private theorem spanMul {s t x : Vertex A} (hx : PairSpan A s t x) (n : Nat) :
    PairSpan A s t (multiple A x n) := by
  induction n with
  | zero => exact ⟨_, _, directionZero A _, directionZero A _, (A.zero_add _).symm⟩
  | succ n ih => exact pairSpanAdd ih hx

private theorem coprimeSpan (cyc : ZeroInv.CyclicGroup A) {s t : Vertex A}
    {d e : Nat} (ds : DirectionIndex A s d) (et : DirectionIndex A t e)
    (one : Nat.gcd d e = 1) (x : Vertex A) : PairSpan A s t x := by
  obtain ⟨g, gen⟩ := generatorExists cyc
  let M n := PairSpan A s t (multiple A g n)
  have both (m n : Nat) : M m → M n → M (Nat.gcd m n) := by
    induction m, n using Nat.gcd.induction with
    | H0 n => simpa only [Nat.gcd_zero_left] using (fun (_ : M 0) (hn : M n) => hn)
    | H1 m n _ ih =>
      intro hm hn
      rw [Nat.gcd_rec]
      refine ih ?_ hm
      have h := spanMul hm (n / m)
      change PairSpan A s t (multiple A (multiple A g m) (n / m)) at h
      rw [multipleMul] at h
      have eq : multiple A g (n % m) =
          A.add (multiple A g n) (A.neg (multiple A g (m * (n / m)))) := by
        calc
          _ = A.add (A.add (multiple A g (n % m)) (multiple A g (m * (n / m))))
              (A.neg (multiple A g (m * (n / m)))) := by
                rw [A.add_assoc, A.add_right_neg, A.add_zero]
          _ = _ := by rw [← multipleAdd, Nat.mod_add_div]
      change PairSpan A s t (multiple A g (n % m))
      rw [eq]
      exact diffSpan hn h
  have hs := (indexGens gen ds).1
  have ht := (indexGens gen et).1
  have key := both d e
    ⟨_, _, hs, directionZero A _, (A.add_zero _).symm⟩
    ⟨_, _, directionZero A _, ht, (A.zero_add _).symm⟩
  rw [one] at key
  have mg : PairSpan A s t g := by simpa only [M, multiple, A.zero_add] using key
  obtain ⟨k, rfl⟩ := represented (gen x)
  exact spanMul mg k

private def triple (D : Directions A S) : Triple A S where
  dir := D.dir
  injective := fun {j k} e => Classical.byContradiction fun h => (D.distinct j k h).1 e
  opposite := by
    intro j k
    by_cases h : j = k
    · subst k
      intro e
      obtain ⟨r, er⟩ := D.named j
      exact D.free j ((A.isInvolution_iff_neg _).mpr
        ⟨fun h0 => S.gens_ne_zero r (er.trans h0), e.symm⟩)
    · exact (D.distinct j k h).2
  support := by
    intro x
    constructor
    · rintro ⟨r, rfl⟩
      exact D.cover r
    · rintro ⟨j, e | e⟩
      · exact e.symm ▸ D.named j
      · obtain ⟨r, er⟩ := D.named j
        obtain ⟨u, eu⟩ := S.gens_neg_closed r
        exact ⟨u, eu.symm.trans ((congrArg A.neg er).trans e.symm)⟩

private def dirs (P : Triple A S) : Directions A S where
  dir := P.dir
  named r := (P.support _).mpr ⟨r, Or.inl rfl⟩
  distinct r s h := ⟨fun e => h (P.injective e), P.opposite r s⟩
  free r e := P.opposite r r ((A.isInvolution_iff_neg _).mp e).2.symm
  cover r := (P.support _).mp ⟨r, rfl⟩

private abbrev Face {n : Nat} {adj : Fin n → Fin n → Prop} (F : Factors adj) :=
  ZeroInv.Closure.Square F

private abbrev step (P : Triple A S) (d : Fin 3) (x : Vertex A) := A.add x (P.dir d)

private abbrev Own (P : Triple A S) (G : Factors (CayleyAdj A S.gens))
    (col d : Fin 3) (x : Vertex A) := G.edge col x (step P d x)

private def Hit (P : Triple A S) (p a : Fin 3) (z : Vertex A) (d : Fin 3) (x : Vertex A) :=
  (d = p ∧ (x = z ∨ x = step P a z)) ∨ (d = a ∧ (x = z ∨ x = step P p z))

private def face (P : Triple A S) (G : Factors (CayleyAdj A S.gens))
    {p a : Fin 3} (ne : p ≠ a) (z : Vertex A)
    (legal : ∀ d x, Hit P p a z d x → Own P G d d x) : Face G where
  red := p
  blue := a
  different := ne
  a := z
  b := step P p z
  c := step P p (step P a z)
  d := step P a z
  ab := legal _ _ (Or.inl ⟨rfl, Or.inl rfl⟩)
  bc := by
    rw [show step P p (step P a z) = step P a (step P p z) from rectangle A ..]
    exact legal _ _ (Or.inr ⟨rfl, Or.inr rfl⟩)
  cd := (G.regular _).symm (legal _ _ (Or.inl ⟨rfl, Or.inr rfl⟩))
  da := (G.regular _).symm (legal _ _ (Or.inr ⟨rfl, Or.inl rfl⟩))

private theorem rim (P : Triple A S) (G : Factors (CayleyAdj A S.gens))
    {p a : Fin 3} (ne : p ≠ a) (z : Vertex A)
    (legal : ∀ d x, Hit P p a z d x → Own P G d d x) (d : Fin 3) (x : Vertex A) :
    (face P G ne z legal).border x (step P d x) ↔ Hit P p a z d x := by
  have uniq (j : Fin 3) (t : Vertex A) :
      SameUndirEdge x (step P d x) t (step P j t) → d = j ∧ x = t :=
    P.positiveEdgeUnique
  have e := rectangle A z (P.dir p) (P.dir a)
  have h₁ := uniq p z
  have h₂ := uniq p (step P a z)
  have h₃ := uniq a z
  have h₄ := uniq a (step P p z)
  simp only [SameUndirEdge, step] at h₁ h₂ h₃ h₄
  change (((x = z ∨ x = step P p (step P a z)) ∧
    (step P d x = step P p z ∨ step P d x = step P a z)) ∨
    ((step P d x = z ∨ step P d x = step P p (step P a z)) ∧
    (x = step P p z ∨ x = step P a z))) ↔ _
  unfold Hit step
  grind (splits := 32) only

private theorem trade {n : Nat} {adj : Fin n → Fin n → Prop} {G : Factors adj}
    (q : Face G) {d : Fin 3} {x y : Fin n} (side : d = q.red ∨ d = q.blue)
    (h : q.border x y) (e : G.edge d x y) :
    q.flip.edge (if d = q.red then q.blue else q.red) x y := by
  apply (q.onBorder h).mpr
  change G.edge (if (if d = q.red then q.blue else q.red) = q.red then q.blue
    else if (if d = q.red then q.blue else q.red) = q.blue then q.red
    else (if d = q.red then q.blue else q.red)) x y
  rcases side with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_right q.different.symm, ite_eq_left rfl]
    exact e
  · rw [ite_eq_right q.different.symm, ite_eq_left rfl]
    exact e

private abbrev Patch (A : FinAbelianGroup) := SectionFour.Square (Vertex A)

private theorem paint {I : Type} (P : Triple A S) (box : I → Patch A) (L : List I)
    (unique : ∀ t ∈ L, ∀ u ∈ L, ∀ d x,
      Hit P (box t).first (box t).second (box t).origin d x →
      Hit P (box u).first (box u).second (box u).origin d x → t = u) :
    ∃ F : Factors (CayleyAdj A S.gens),
      (∀ d x, (∀ t ∈ L, ¬ Hit P (box t).first (box t).second (box t).origin d x) →
        Own P F d d x) ∧
      ∀ t ∈ L, ∀ d x, Hit P (box t).first (box t).second (box t).origin d x →
        Own P F (if d = (box t).first then (box t).second else (box t).first) d x := by
  classical
  induction L with
  | nil =>
    exact ⟨ZeroInv.Closure.initial (dirs P), fun _ _ _ => Or.inl rfl,
      fun _ h => (List.not_mem_nil h).elim⟩
  | cons t L ih =>
    obtain ⟨F, off, on⟩ := ih (fun u hu v hv => unique u (List.mem_cons_of_mem t hu)
      v (List.mem_cons_of_mem t hv))
    by_cases dup : t ∈ L
    · refine ⟨F, fun d x h => off d x (fun u hu => h u (List.mem_cons_of_mem t hu)), ?_⟩
      intro u hu
      exact on u ((List.mem_cons.mp hu).elim (fun e => e.symm ▸ dup) id)
    let b := box t
    have legal (d x) (hit : Hit P b.first b.second b.origin d x) : Own P F d d x :=
      off d x (fun u hu hh => dup ((unique t (List.mem_cons_self ..) u
        (List.mem_cons_of_mem t hu) d x hit hh).symm ▸ hu))
    let q := face P F b.different b.origin legal
    have eqv := rim P F b.different b.origin legal
    refine ⟨q.flip, fun d x h => (q.offBorder (fun hc => h t (List.mem_cons_self ..)
      ((eqv d x).mp hc))).mpr (off d x (fun u hu => h u (List.mem_cons_of_mem t hu))), ?_⟩
    intro u hu d x hit
    rcases List.mem_cons.mp hu with rfl | mem
    · exact trade q (Or.elim hit (fun e => Or.inl e.1) (fun e => Or.inr e.1))
        ((eqv d x).mpr hit) (legal d x hit)
    · exact (q.offBorder (fun hc => dup ((unique u (List.mem_cons_of_mem t mem) t
        (List.mem_cons_self ..) d x hit ((eqv d x).mp hc)) ▸ mem))).mpr (on u mem d x hit)

private def col : Bool → Fin 3
  | false => 1
  | true => 2

private inductive Tile (h : Nat)
  | band (p : Bool) (r : Fin h)
  | fibre (r : Fin h)
  deriving DecidableEq

private inductive Port (h : Nat)
  | band (r : Fin h) (upper : Bool)
  | fibre (r : Fin h) (upper : Bool)
  deriving DecidableEq

private def tip (x d : Vertex A) : Bool → Vertex A
  | false => x
  | true => A.add x d

private structure Layout (A : FinAbelianGroup) (h : Nat) where
  useBand : Bool → Fin h → Prop
  base : Bool → Fin h → Vertex A
  extra : Bool
  z : Fin h → Vertex A

private def Layout.live {h} (N : Layout A h) : Tile h → Prop
  | .band p r => N.useBand p r
  | .fibre _ => N.extra = true

private def boxOf {h} (N : Layout A h) : Tile h → Patch A
  | .band p r => ⟨N.base p r, 0, col p, by cases p <;> decide⟩
  | .fibre r => ⟨N.z r, 1, 2, by decide⟩

private def owner {h : Nat} (p : Bool) : Port h → Tile h
  | .band r _ => .band p r
  | .fibre r _ => .fibre r

private def hpos {h} (P : Triple A S) (N : Layout A h) (p : Bool) : Port h → Vertex A
  | .band r e => tip (N.base p r) (P.dir 0) e
  | .fibre r e => tip (N.z r) (P.dir (col (!p))) e

private def apos {h} (P : Triple A S) (N : Layout A h) (p : Bool) (r : Fin h) :=
  tip (N.base p r) (P.dir (col p))

private abbrev touches {h} (P : Triple A S) (N : Layout A h) (t : Tile h) :=
  Hit P (boxOf N t).first (boxOf N t).second (boxOf N t).origin

private theorem htouch {h} (P : Triple A S) (N : Layout A h) (p : Bool) (t : Tile h) (x) :
    touches P N t (col p) x ↔ ∃ e, owner p e = t ∧ x = hpos P N p e := by
  have liftB (b : Bool) (r : Fin h) :
      (∃ e, owner p e = Tile.band b r ∧ x = hpos P N p e) ↔
        p = b ∧ (x = N.base p r ∨ x = step P 0 (N.base p r)) := by
    constructor
    · rintro ⟨e, he, hx⟩
      cases e with
      | fibre j s => cases he
      | band j s =>
        change Tile.band p j = Tile.band b r at he
        cases he
        cases s with
        | false => exact ⟨rfl, Or.inl hx⟩
        | true => exact ⟨rfl, Or.inr hx⟩
    · rintro ⟨rfl, h | h⟩
      · exact ⟨.band r false, rfl, h⟩
      · exact ⟨.band r true, rfl, h⟩
  cases t with
  | band b r =>
    rw [liftB]
    cases p <;> cases b <;> simp [touches, Hit, boxOf, col]
  | fibre r =>
    constructor
    · intro e
      have hs : x = N.z r ∨ x = step P (col (!p)) (N.z r) := by
        cases p <;> simpa [touches, Hit, boxOf, col] using e
      rcases hs with h | h
      · exact ⟨.fibre r false, rfl, h⟩
      · exact ⟨.fibre r true, rfl, h⟩
    · rintro ⟨e, he, hx⟩
      cases e with
      | band j s => cases he
      | fibre j s =>
        change Tile.fibre j = Tile.fibre r at he
        have jr : j = r := by cases he; rfl
        subst j
        have alt : x = N.z r ∨ x = step P (col (!p)) (N.z r) := by
          cases s with
          | false => exact Or.inl hx
          | true => exact Or.inr hx
        cases p <;> simpa [touches, Hit, boxOf, col] using alt

private theorem atouch {h} (P : Triple A S) (N : Layout A h) (t : Tile h) (x) :
    touches P N t 0 x ↔ ∃ p r e, t = .band p r ∧ x = apos P N p r e := by
  cases t with
  | band p r =>
    have row : touches P N (.band p r) 0 x ↔
        x = N.base p r ∨ x = step P (col p) (N.base p r) := by
      cases p <;> simp [touches, Hit, boxOf, col]
    constructor
    · intro h'
      rcases row.mp h' with e | e
      · exact ⟨p, r, false, rfl, e⟩
      · exact ⟨p, r, true, rfl, e⟩
    · rintro ⟨b, s, e, eq, hx⟩
      cases eq
      apply row.mpr
      cases e with
      | false => exact Or.inl hx
      | true => exact Or.inr hx
  | fibre r =>
    constructor
    · simp [touches, Hit, boxOf]
    · rintro ⟨b, s, e, eq, _⟩
      cases eq

private structure Packing {h} (P : Triple A S) (N : Layout A h) : Prop where
  horizontal : ∀ p e f, N.live (owner p e) → N.live (owner p f) →
    hpos P N p e = hpos P N p f → e = f
  axial : ∀ p r e b s f, N.useBand p r → N.useBand b s →
    apos P N p r e = apos P N b s f → p = b ∧ r = s ∧ e = f

private theorem layoutFactors {h} (P : Triple A S) (N : Layout A h) (pack : Packing P N) :
    ∃ F : Factors (CayleyAdj A S.gens),
      (∀ d x, (∀ t, N.live t → ¬ touches P N t d x) → Own P F d d x) ∧
      ∀ t, N.live t → ∀ d x, touches P N t d x →
        Own P F (if d = (boxOf N t).first then (boxOf N t).second else (boxOf N t).first) d x := by
  classical
  let rows := List.finRange h
  let L := ((rows.map (Tile.band false) ++ rows.map (Tile.band true)) ++ rows.map Tile.fibre).filter
    (fun t => decide (N.live t))
  have mem (t : Tile h) : t ∈ L ↔ N.live t := by
    cases t with
    | band p r => cases p <;> simp [L, rows]
    | fibre r => simp [L, rows]
  obtain ⟨F, free, put⟩ := paint P (boxOf N) L (by
    intro t ht u hu d x l k
    have H (p) (eq : d = col p) : t = u := by
      obtain ⟨v, ev, hv⟩ := (htouch P N p t x).mp (eq ▸ l)
      obtain ⟨w, ew, hw⟩ := (htouch P N p u x).mp (eq ▸ k)
      exact ev.symm.trans ((congrArg (owner p) (pack.horizontal p v w
        (ev.symm ▸ (mem t).mp ht) (ew.symm ▸ (mem u).mp hu) (hv.symm.trans hw))).trans ew)
    rcases finThree d with hd | hd | hd
    · obtain ⟨p, r, e, et, hx⟩ := (atouch P N t x).mp (hd ▸ l)
      obtain ⟨b, s, f, eu, hy⟩ := (atouch P N u x).mp (hd ▸ k)
      have liveT := (mem t).mp ht
      have liveU := (mem u).mp hu
      rw [et] at liveT
      rw [eu] at liveU
      obtain ⟨ep, er, _⟩ := pack.axial p r e b s f liveT liveU (hx.symm.trans hy)
      rw [et, eu, ep, er]
    · exact H false hd
    · exact H true hd)
  exact ⟨F, fun d x h => free d x (fun t ht => h t ((mem t).mp ht)),
    fun t ht => put t ((mem t).mpr ht)⟩

private theorem interval {T : Type} (f : Nat → T) {s t : Nat} (st : s ≤ t)
    (go : ∀ n, s ≤ n → n < t → f n = f (n + 1)) : f s = f t := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := by omega
    rfl
  | succ t ih =>
    by_cases e : s = t + 1
    · rw [e]
    · exact (ih (by omega) (fun n hn ht => go n hn (by omega))).trans (go t (by omega) (by omega))

private theorem equalRails {T : Type} (X Y : Nat → T) {q h u : Nat}
    (hh : 3 ≤ h) (gap : 2 * h ≤ u) (endGap : u + 2 * h ≤ q)
    (wrap : X q = X 0)
    (bridge : ∀ t, t < 2 * h - 1 →
      let v := if t % 2 = 0 then t else t + u
      X t = Y v ∧ X (t + 1) = Y (v + 1))
    (xfree : ∀ t, 2 * h - 1 ≤ t → t < q → X t = X (t + 1))
    (yfree : ∀ t, t < q →
      (∀ i, i < 2 * h - 1 → (if i % 2 = 0 then i else i + u) ≠ t) → Y t = Y (t + 1)) :
    ∀ t, t < q → X t = X 0 ∧ Y t = X 0 := by
  let k := 2 * h - 1
  have last : X k = X 0 := (interval X (show k ≤ q by dsimp [k]; omega)
    (fun n hn ht => xfree n hn ht)).trans wrap
  have middle (t : Nat) (ht : t + 2 < k) : X (t + 1) = X (t + 2) := by
    have l := bridge t (by dsimp [k] at ht; omega)
    have r := bridge (t + 2) ht
    dsimp only at l r
    by_cases ev : t % 2 = 0
    · have ev' : (t + 2) % 2 = 0 := by omega
      rw [ite_eq_left ev] at l
      rw [ite_eq_left ev'] at r
      exact l.2.trans ((yfree (t + 1) (by dsimp [k] at ht; omega) (by
        intro i hi
        split <;> dsimp [k] at ht <;> omega)).trans r.1.symm)
    · have ev' : (t + 2) % 2 ≠ 0 := by omega
      rw [ite_eq_right ev] at l
      rw [ite_eq_right ev'] at r
      have w := yfree (t + u + 1) (by dsimp [k] at ht; omega) (by
        intro i hi
        split <;> dsimp [k] at ht <;> omega)
      exact l.2.trans (w.trans ((congrArg Y (by omega : t + u + 1 + 1 = t + 2 + u)).trans r.1.symm))
  have start : X 1 = X 0 := by
    have l := bridge (k - 1) (by dsimp [k]; omega)
    have r := bridge 1 (by omega)
    dsimp only at l r
    rw [ite_eq_left (by dsimp [k]; omega : (k - 1) % 2 = 0),
      show k - 1 + 1 = k by dsimp [k]; omega] at l
    change X 1 = Y (1 + u) ∧ X 2 = Y (1 + u + 1) at r
    have gapWalk := interval Y (show k ≤ 1 + u by dsimp [k]; omega) (by
      intro n hn ht
      apply yfree n (by omega)
      intro i hi
      split <;> dsimp [k] at hn <;> omega)
    exact r.1.trans (gapWalk.symm.trans (l.2.symm.trans last))
  have xall (t : Nat) (ht : t ≤ q) : X t = X 0 := by
    by_cases hi : k ≤ t
    · exact (interval X hi (fun n hn hn' => xfree n hn (by omega))).symm.trans last
    by_cases z : t = 0
    · rw [z]
    refine (interval X (show 1 ≤ t by omega) ?_).symm.trans start
    intro n hn hn'
    have e := middle (n - 1) (by omega)
    simpa only [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] using e
  have yedge (t : Nat) (ht : t < q) : Y t = Y (t + 1) := by
    by_cases e : ∃ i, i < 2 * h - 1 ∧ (if i % 2 = 0 then i else i + u) = t
    · obtain ⟨i, hi, ei⟩ := e
      have w := bridge i hi
      dsimp only at w
      rw [ei] at w
      exact w.1.symm.trans ((xall i (by omega)).trans ((xall (i + 1) (by omega)).symm.trans w.2))
    · exact yfree t ht (fun i hi eq => e ⟨i, hi, eq⟩)
  have zy : X 0 = Y 0 := (bridge 0 (by omega)).1
  exact fun t ht => ⟨xall t (by omega),
    (interval Y (Nat.zero_le t) (fun n _ hn => yedge n (by omega))).symm.trans zy.symm⟩

private theorem alignedRails {T : Type} (X Y : Nat → T) {q h : Nat} (v : Nat → Nat)
    (hh : 3 ≤ h) (bound : 2 * h ≤ q) (wrap : X q = X 0)
    (far : ∀ t, t < 2 * h - 2 → t % 2 = 1 → 2 * h - 3 < v t ∧ v t < q)
    (evenLink : ∀ t, t < 2 * h - 2 → t % 2 = 0 → X t = Y t ∧ X (t + 1) = Y (t + 1))
    (oddLink : ∀ t, t < 2 * h - 2 → t % 2 = 1 →
      X t = X (v t) ∧ X (t + 1) = X (v t + 1))
    (xfree : ∀ t, 2 * h - 2 ≤ t → t < q →
      (∀ i, i < 2 * h - 2 → i % 2 = 1 → v i ≠ t) → X t = X (t + 1))
    (yfree : ∀ t, t < q → (t < 2 * h - 2 → t % 2 ≠ 0) → Y t = Y (t + 1)) :
    ∀ t, t < q → X t = X 0 ∧ Y t = X 0 := by
  let s := 2 * h - 3
  have hs : s < 2 * h - 2 ∧ s % 2 = 1 := by dsimp [s]; omega
  have short (t : Nat) (ht : t < s) (odd : t % 2 = 1) : X t = X (t + 1) := by
    have l := evenLink (t - 1) (by omega) (by omega)
    have r := evenLink (t + 1) (by omega) (by omega)
    rw [show t - 1 + 1 = t by omega] at l
    exact l.2.trans ((yfree t (by omega) (by omega)).trans r.1.symm)
  have longStep (t : Nat) (lo : s < t) (hi : t < q) (ne : t ≠ v s) : X t = X (t + 1) := by
    by_cases hit : ∃ i, i < 2 * h - 2 ∧ i % 2 = 1 ∧ v i = t
    · obtain ⟨i, ib, io, rfl⟩ := hit
      have link := oddLink i ib io
      have ine : i ≠ s := fun e => ne (congrArg v e)
      exact link.1.symm.trans ((short i (by dsimp [s] at *; omega) io).trans link.2)
    · apply xfree t (by dsimp [s] at lo; omega) hi
      exact fun i ib io e => hit ⟨i, ib, io, e⟩
  obtain ⟨low, high⟩ := far s hs.1 hs.2
  have mid := interval X (show s + 1 ≤ v s by omega) (fun n hn hn' =>
    longStep n (by omega) (by omega) (by omega))
  have link := oddLink s hs.1 hs.2
  have se : X s = X (s + 1) := link.1.trans mid.symm
  have ve : X (v s) = X (v s + 1) := link.1.symm.trans (se.trans link.2)
  have large (t : Nat) (lo : s ≤ t) (hi : t ≤ q) : X t = X 0 := by
    refine (interval X hi ?_).trans wrap
    intro n hn hn'
    by_cases a : n = s
    · exact a.symm ▸ se
    by_cases b : n = v s
    · exact b.symm ▸ ve
    exact longStep n (by omega) hn' b
  have oddAt (n : Nat) (hn : n < 2 * h - 2) (parity : n % 2 = 1) :
      X n = X 0 ∧ X (n + 1) = X 0 := by
    obtain ⟨lo, hi⟩ := far n hn parity
    have w := oddLink n hn parity
    exact ⟨w.1.trans (large _ (by omega) (by omega)), w.2.trans (large _ (by omega) (by omega))⟩
  have allX (n : Nat) (hn : n ≤ q) : X n = X 0 := by
    by_cases b : s ≤ n
    · exact large _ b hn
    by_cases e : n = 0
    · rw [e]
    by_cases o : n % 2 = 1
    · exact (oddAt n (by omega) o).1
    · simpa only [show n - 1 + 1 = n by omega] using (oddAt (n - 1) (by omega) (by omega)).2
  have allY (n : Nat) (hn : n < q) : Y n = Y (n + 1) := by
    by_cases ev : n < 2 * h - 2 ∧ n % 2 = 0
    · have e := evenLink n ev.1 ev.2
      exact e.1.symm.trans ((allX n (by omega)).trans ((allX (n + 1) (by omega)).symm.trans e.2))
    · exact yfree n hn (fun h p => ev ⟨h, p⟩)
  exact fun t ht => ⟨allX t (by omega),
    (interval Y (Nat.zero_le t) (fun n _ hn => allY n (by omega))).symm.trans
      (evenLink 0 (by omega) rfl).1.symm⟩

private theorem sumPerm {L R : List Int} (h : L.Perm R) : L.sum = R.sum := by
  simp only [List.sum_eq_foldr]
  refine h.foldr_eq' ?_ (0 : Int)
  intro _ _ _ _ _
  exact Int.add_left_comm ..

private theorem flux {I : Type} (d : Vertex A)
    (label : Vertex A → I) (keep : ∀ x, label (A.add x d) = label x)
    (f : Vertex A → Int) (r : I) (cuts : List (Vertex A)) (nd : cuts.Nodup)
    (loc : ∀ x ∈ cuts, label x = r)
    (rest : ∀ x, label x = r → x ∉ cuts → f (A.add x d) = f x) :
    (cuts.map (fun x => f (A.add x d) - f x)).sum = 0 := by
  classical
  let L := List.finRange A.order
  let T x := A.add x d
  let w (x : Vertex A) := if label x = r then f x else 0
  let g x := w (T x) - w x
  have perm : (L.map T).Perm L := by
    apply (List.perm_ext_iff_of_nodup
      (List.Pairwise.map T (fun _ _ h e => h (A.add_right_cancel e)) (List.nodup_finRange _))
      (List.nodup_finRange _)).mpr
    intro x
    refine ⟨fun _ => List.mem_finRange _, fun _ => List.mem_map.mpr ⟨A.add x (A.neg d),
      List.mem_finRange _, ?_⟩⟩
    dsimp [T]
    rw [A.add_assoc, A.add_left_neg, A.add_zero]
  have sumDiff (xs : List (Vertex A)) : (xs.map g).sum =
      ((xs.map T).map w).sum - (xs.map w).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      dsimp only [g]
      omega
  have total : (L.map g).sum = 0 := by
    rw [sumDiff, sumPerm (perm.map w)]
    omega
  let tail := L.filter (fun x => decide (x ∉ cuts))
  have dis (x : Vertex A) : x ∈ tail ↔ x ∉ cuts := by simp [tail, L]
  have per : (cuts ++ tail).Perm L := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨nd,
      (List.nodup_finRange _).filter _, fun x hx y hy e => (dis _).mp hy (e ▸ hx)⟩)
      (List.nodup_finRange _)).mpr
    intro x
    rw [List.mem_append, dis]
    exact ⟨fun _ => List.mem_finRange _, fun _ => Classical.em _⟩
  have z (x) (hx : x ∈ tail) : g x = 0 := by
    have ho := (dis x).mp hx
    by_cases c : label x = r
    · simp [g, w, T, keep, c, rest x c ho]
    · simp [g, w, T, keep, c]
  have zeros (xs : List (Vertex A)) (hz : ∀ x ∈ xs, g x = 0) : (xs.map g).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, hz x (List.mem_cons_self ..),
        ih (fun v hv => hz v (List.mem_cons_of_mem x hv)), Int.zero_add]
  have e := (sumPerm (per.map g)).trans total
  rw [List.map_append, List.sum_append_int, zeros tail z, Int.add_zero] at e
  have m : cuts.map (fun x => f (A.add x d) - f x) = cuts.map g :=
    List.map_congr_left (fun x hx => by simp [g, w, T, keep, loc x hx])
  rwa [m]

private def resid {h : Nat} (hp : 0 < h) (n : Nat) : Fin h := ⟨n % h, Nat.mod_lt _ hp⟩

private theorem advanceEq {h : Nat} (hp : 0 < h) (t : Nat) :
    cycNext hp (resid hp t) = resid hp (t + 1) := Fin.ext (Nat.mod_add_mod t h 1)

private theorem wrapAt {h : Nat} (hp : 0 < h) (r : Fin h) : resid hp r.val = r :=
  Fin.ext (Nat.mod_eq_of_lt r.isLt)

private theorem noFlux {h : Nat} (hp : 0 < h) (odd : h % 2 = 1)
    (D G : Fin h → Int) (lim : ∀ r, -1 ≤ D r ∧ D r ≤ 1)
    (law : ∀ r, D r + D (cycNext hp r) + 2 * G (cycNext hp r) = 0)
    (mode : (∀ r, G r = 0) ∨ ∃ r, D r = 0) :
    (∀ r, D r = 0) ∧ ∀ r, G r = 0 := by
  let atN := resid hp
  have zeroD : ∀ r, D r = 0 := by
    rcases mode with clean | ⟨s, hs⟩
    · have stepD (n) : D (atN (n + 1)) = -D (atN n) := by
        have e := law (resid hp n)
        rw [clean, advanceEq] at e
        change D (resid hp (n + 1)) = -D (resid hp n)
        omega
      have alt (n) : D (atN n) = if n % 2 = 0 then D (atN 0) else -D (atN 0) := by
        induction n with
        | zero => rfl
        | succ n ih =>
          by_cases ev : n % 2 = 0
          · rw [stepD, ih, ite_eq_left ev, ite_eq_right (by omega : (n + 1) % 2 ≠ 0)]
          · rw [stepD, ih, ite_eq_right ev, ite_eq_left (by omega : (n + 1) % 2 = 0)] <;> omega
      have endEq : atN h = atN 0 := Fin.ext (by simp [atN, resid])
      have e := alt h
      rw [endEq, ite_eq_right (by omega : h % 2 ≠ 0)] at e
      have base : D (atN 0) = 0 := by omega
      intro r
      have rr := alt r.val
      rw [base] at rr
      simpa [atN, wrapAt] using rr
    · have seq (n : Nat) : D (atN (s.val + n)) = 0 := by
        induction n with
        | zero => simpa [atN, wrapAt] using hs
        | succ n ih =>
          have e := law (atN (s.val + n))
          have b := lim (cycNext hp (atN (s.val + n)))
          rw [ih] at e
          have ez : D (cycNext hp (atN (s.val + n))) = 0 := by omega
          simpa only [atN, advanceEq, Nat.add_assoc] using ez
      intro r
      have v := seq (h - s.val + r.val)
      have e : s.val + (h - s.val + r.val) = h + r.val := by have := s.isLt; omega
      simpa [atN, e, resid, Nat.mod_eq_of_lt r.isLt] using v
  refine ⟨zeroD, fun r => ?_⟩
  let prev := resid hp (if r.val = 0 then h - 1 else r.val - 1)
  have e : cycNext hp prev = r := by
    apply Fin.ext
    dsimp [prev, resid, cycNext]
    have hr := r.isLt
    split
    · rename_i hr0
      rw [Nat.mod_eq_of_lt (by omega : h - 1 < h), show h - 1 + 1 = h by omega,
        Nat.mod_self, hr0]
    · rw [Nat.mod_eq_of_lt (by omega : r.val - 1 < h),
        show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt hr]
  have he := law prev
  rw [e, zeroD, zeroD] at he
  omega

private structure Horizontal {h} (P : Triple A S) (N : Layout A h) (p : Bool)
    (f : Vertex A → Int) : Prop where
  plain : ∀ x, (∀ e, N.live (owner p e) → hpos P N p e ≠ x) → f (step P (col p) x) = f x
  across : ∀ r, N.useBand p r →
    let x := N.base p r
    f x = f (step P 0 x) ∧ f (step P (col p) x) = f (step P (col p) (step P 0 x))
  inside : ∀ r, N.extra = true →
    let x := N.z r
    f x = f (step P (col (!p)) x) ∧
      f (step P (col p) x) = f (step P (col p) (step P (col (!p)) x))

private theorem nextInj {h} (hp : 0 < h) : Function.Injective (cycNext hp) := by
  have val (r : Fin h) : (cycNext hp r).val = if r.val + 1 < h then r.val + 1 else 0 := by
    dsimp [cycNext]
    split
    · rename_i e
      exact Nat.mod_eq_of_lt e
    · rename_i e
      rw [show r.val + 1 = h by have := r.isLt; omega, Nat.mod_self]
  intro r s eq
  have v := congrArg Fin.val eq
  rw [val, val] at v
  apply Fin.ext
  have := r.isLt
  have := s.isLt
  split at v <;> split at v <;> omega

private theorem restoreHorizontal {h} (P : Triple A S) (N : Layout A h) (pack : Packing P N)
    (p : Bool) (hp : 0 < h) (odd : h % 2 = 1) (l : Vertex A → Fin h)
    (la : ∀ x, l (step P 0 x) = cycNext hp (l x))
    (lh : ∀ b x, l (step P (col b) x) = l x)
    (lb : ∀ b r, N.useBand b r → l (N.base b r) = r)
    (lz : ∀ r, N.extra = true → l (N.z r) = r)
    (missing : N.extra = true → ∃ r, ¬ N.useBand p r)
    (f : Vertex A → Int) (small : ∀ x, f x = 0 ∨ f x = 1) (H : Horizontal P N p f) :
    ∀ x, f (step P (col p) x) = f x := by
  classical
  let delta x := f (step P (col p) x) - f x
  let D (r : Fin h) := if N.useBand p r then delta (N.base p r) else 0
  let G (r : Fin h) := if N.extra = true then delta (N.z r) else 0
  have port (e : Port h) (he : N.live (owner p e)) : delta (hpos P N p e) =
      match e with | .band r _ => D r | .fibre r _ => G r := by
    cases e with
    | band r b =>
      change N.useBand p r at he
      have w := H.across r he
      dsimp only at w
      cases b
      · exact (ite_eq_left he).symm
      · change f (step P (col p) (step P 0 (N.base p r))) - f (step P 0 (N.base p r)) = D r
        rw [← w.2, ← w.1]
        exact (ite_eq_left he).symm
    | fibre r b =>
      change N.extra = true at he
      have w := H.inside r he
      dsimp only at w
      cases b
      · exact (ite_eq_left he).symm
      · change f (step P (col p) (step P (col (!p)) (N.z r))) - f (step P (col (!p)) (N.z r)) = G r
        rw [← w.2, ← w.1]
        exact (ite_eq_left he).symm
  have law (r : Fin h) : D r + D (cycNext hp r) + 2 * G (cycNext hp r) = 0 := by
    let s := cycNext hp r
    let L : List (Port h) := [.band r true, .band s false, .fibre s false, .fibre s true]
    let U := L.filter (fun e => decide (N.live (owner p e)))
    have mem (e : Port h) : e ∈ U ↔ e ∈ L ∧ N.live (owner p e) := by simp [U]
    have near (e : Port h) (he : N.live (owner p e)) :
        e ∈ L ↔ l (hpos P N p e) = s := by
      cases e with
      | band i b =>
        change N.useBand p i at he
        cases b
        · simp [L, hpos, tip, lb p i he]
        · change Port.band i true ∈ L ↔ l (step P 0 (N.base p i)) = cycNext hp r
          rw [la, lb p i he]
          simpa [L] using (show i = r ↔ cycNext hp i = cycNext hp r from
            ⟨congrArg (cycNext hp), fun v => nextInj hp v⟩)
      | fibre i b =>
        change N.extra = true at he
        cases b
        · simp [L, hpos, tip, lz i he]
        · change Port.fibre i true ∈ L ↔ l (step P (col (!p)) (N.z i)) = s
          simp [L, lh, lz i he]
    have nd : U.Nodup := (show L.Nodup by simp [L, List.nodup_cons]).filter _
    let pts := U.map (hpos P N p)
    have nd' : pts.Nodup := List.pairwise_map.mpr (nd.imp_of_mem (fun {v w} ha hb hab eq =>
      hab (pack.horizontal p v w ((mem v).mp ha).2 ((mem w).mp hb).2 eq)))
    have e := flux (P.dir (col p)) l (lh p) f s pts nd' (by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      obtain ⟨m, hv⟩ := (mem v).mp hv
      exact (near v hv).mp m) (by
      intro x hx outside
      apply H.plain
      intro v hv eq
      exact outside (List.mem_map.mpr ⟨v, (mem v).mpr
        ⟨(near v hv).mpr (eq.symm ▸ hx), hv⟩, eq⟩))
    change (pts.map delta).sum = 0 at e
    let weight : Port h → Int
      | .band i _ => D i
      | .fibre i _ => G i
    have m : pts.map delta = U.map weight := by
      change (U.map (hpos P N p)).map delta = U.map weight
      rw [List.map_map]
      apply List.map_congr_left
      intro v hv
      have val := port v ((mem v).mp hv).2
      cases v <;> exact val
    rw [m] at e
    change D r + D s + 2 * G s = 0
    by_cases a : N.useBand p r <;> by_cases b : N.useBand p s <;> cases c : N.extra <;>
      simp [U, L, Layout.live, owner, weight, D, G, a, b, c] at e ⊢ <;> omega
  have lim (r) : -1 ≤ D r ∧ D r ≤ 1 := by
    dsimp only [D]
    split
    · dsimp only [delta]
      rcases small (step P (col p) (N.base p r)) with e | e <;>
        rcases small (N.base p r) with g | g <;> omega
    · decide
  have md : (∀ r, G r = 0) ∨ ∃ r, D r = 0 := by
    cases e : N.extra with
    | false => exact Or.inl (fun r => by simp [G, e])
    | true =>
      obtain ⟨r, hr⟩ := missing e
      exact Or.inr ⟨r, by simp [D, hr]⟩
  obtain ⟨zd, zg⟩ := noFlux hp odd D G lim law md
  intro x
  by_cases e : ∃ v, N.live (owner p v) ∧ hpos P N p v = x
  · obtain ⟨v, hv, rfl⟩ := e
    have w := port v hv
    have zz : delta (hpos P N p v) = 0 := by
      cases v <;> first | exact w.trans (zd _) | exact w.trans (zg _)
    dsimp only [delta] at zz
    omega
  · exact H.plain _ (fun v hv eq => e ⟨v, hv, eq⟩)

private theorem throughCoset {T : Type} {s : Vertex A} (f : Vertex A → T)
    (stepEq : ∀ x, f (A.add x s) = f x) {x y : Vertex A} (rel : InSameCoset A s x y) :
    f x = f y := by
  obtain ⟨w, hw, rfl⟩ := rel
  obtain ⟨k, rfl⟩ := represented hw
  clear hw
  induction k with
  | zero => rw [multiple, A.add_zero]
  | succ k ih =>
    change f x = f (A.add x (A.add (multiple A s k) s))
    rw [← A.add_assoc, stepEq]
    exact ih

private theorem cutPath {T : Type} {h : Nat} (hp : 0 < h) (f : Fin h → T) (hole : Fin h)
    (edges : ∀ r, r ≠ hole → f r = f (cycNext hp r)) (r s : Fin h) : f r = f s := by
  let g n := f (resid hp n)
  have endEq : g h = g 0 := congrArg f (Fin.ext (by simp [resid]))
  have go (n : Nat) (hn : n < h) (ne : n ≠ hole.val) : g n = g (n + 1) := by
    change f (resid hp n) = f (resid hp (n + 1))
    rw [← advanceEq hp n]
    exact edges _ (fun e => ne ((Nat.mod_eq_of_lt hn).symm.trans (congrArg Fin.val e)))
  have all (v : Fin h) : f v = g 0 := by
    have ev : g v.val = f v := congrArg f (wrapAt hp v)
    by_cases lo : v.val ≤ hole.val
    · exact ev.symm.trans (interval g (Nat.zero_le v.val) (fun n _ hn =>
        go n (by have := v.isLt; omega) (by omega))).symm
    · exact ev.symm.trans ((interval g (Nat.le_of_lt v.isLt) (fun n hn hn' =>
        go n hn' (by omega))).trans endEq)
  exact (all r).trans (all s).symm

private abbrev X (a : Vertex A) := multiple A a
private abbrev Y (a b : Vertex A) (t : Nat) := A.add (X a t) b

private def farCol (q h u t : Nat) := if t < h then q + t - u else t + u
private def width (m : Bool) (h : Nat) := if m then 2 * h - 2 else 2 * h - 1

private def par : Bool → Nat
  | false => 0
  | true => 1

private def pick {h : Nat} (p : Bool) (r : Fin h) :=
  if r.val % 2 = par p then r.val else r.val + h

private theorem pickProps {h : Nat} (odd : h % 2 = 1) (p : Bool) (r : Fin h) :
    pick p r < 2 * h ∧ (pick p r) % 2 = par p ∧ (pick p r) % h = r.val := by
  have hr := r.isLt
  unfold pick
  by_cases e : r.val % 2 = par p
  · rw [ite_eq_left e]
    exact ⟨by omega, e, Nat.mod_eq_of_lt hr⟩
  · rw [ite_eq_right e]
    refine ⟨by omega, ?_, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]⟩
    cases p <;> dsimp [par] at e ⊢ <;> omega

private theorem pickAt {h : Nat} (hp : 0 < h) (odd : h % 2 = 1) (p : Bool) {t : Nat}
    (ht : t < 2 * h) (ev : t % 2 = par p) : pick p (resid hp t) = t := by
  change (if (t % h) % 2 = par p then t % h else t % h + h) = t
  by_cases low : t < h
  · rw [Nat.mod_eq_of_lt low, ite_eq_left ev]
  · have rem : t % h = t - h := by rw [modInTwoPeriods ht, ite_eq_right low]
    have flip : (t - h) % 2 ≠ par p := by cases p <;> dsimp [par] at ev ⊢ <;> omega
    rw [rem, ite_eq_right flip] <;> omega

private structure Board (A : FinAbelianGroup) (S : SixRegCayley A) (P : Triple A S) (h : Nat) where
  three : 3 ≤ h
  odd : h % 2 = 1
  q : Nat
  u : Nat
  nested : Bool
  wide : 7 * h ≤ q
  wrap : X (P.dir 0) q = A.zero
  inj : ∀ {i j}, i < q → j < q → X (P.dir 0) i = X (P.dir 0) j → i = j
  apart : ∀ i j, X (P.dir 0) i ≠ Y (P.dir 0) (P.dir 1) j
  cover : ∀ x, ∃ t, t < q ∧ (x = X (P.dir 0) t ∨ x = Y (P.dir 0) (P.dir 1) t)
  equalCase : nested = false → 2 * h ≤ u ∧ u + 2 * h ≤ q ∧ P.dir 2 = Y (P.dir 0) (P.dir 1) u
  doubleCase : nested = true → h ≤ u ∧ 2 * u ≤ q ∧ P.dir 2 = X (P.dir 0) u
  lab : Vertex A → Fin h
  same : ∀ x y, lab x = lab y ↔ InSameCoset A (P.dir 1) x y
  scalar : ∀ t, (lab (X (P.dir 0) t)).val = t % h
  along : ∀ x, lab (step P 0 x) = cycNext (by omega) (lab x)
  stays : ∀ p x, lab (step P (col p) x) = lab x
  equalSub : nested = false → InDirection A (P.dir 2) (P.dir 1)
  doubleSub : InDirection A (P.dir 2) (A.add (P.dir 1) (P.dir 1))

variable {h : Nat} {P : Triple A S}

private def start (B : Board A S P h) (p : Bool) (t : Nat) :=
  if B.nested = true ∧ p = true ∧ t < h then farCol B.q h B.u t else t

private def outer (B : Board A S P h) (p : Bool) (t : Nat) :=
  if p then
    if B.nested then X (P.dir 0) (farCol B.q h B.u t)
    else Y (P.dir 0) (P.dir 1) (t + B.u)
  else Y (P.dir 0) (P.dir 1) t

private def layout (B : Board A S P h) : Layout A h where
  useBand p r := pick p r < width B.nested h
  base p r := X (P.dir 0) (start B p (pick p r))
  extra := B.nested
  z r := A.add (X (P.dir 0) (2 * h + r.val)) (A.neg (P.dir 1))

private theorem farBounds (B : Board A S P h) (m : B.nested = true) {t : Nat}
    (ht : t < 2 * h - 2) (_ot : t % 2 = 1) :
    2 * h - 3 < farCol B.q h B.u t ∧ farCol B.q h B.u t + 1 < B.q ∧
    (t < h → 3 * h ≤ farCol B.q h B.u t) := by
  have w := B.wide
  have odd := B.odd
  obtain ⟨lower, upper, _⟩ := B.doubleCase m
  unfold farCol
  split
  · have gap : t + 1 < h := by omega
    omega
  · omega

private theorem ynext (a b : Vertex A) (t : Nat) : A.add (Y a b t) a = Y a b (t + 1) :=
  rectangle A (X a t) b a

private theorem ends (B : Board A S P h) (p : Bool) (r : Fin h) :
    let t := pick p r
    let x := (layout B).base p r
    (x = X (P.dir 0) t ∧ step P (col p) x = outer B p t) ∨
    (x = outer B p t ∧ step P (col p) x = X (P.dir 0) t) := by
  dsimp only
  cases p with
  | false => exact Or.inl ⟨by simp [layout, start], by simp [layout, start, step, outer, col, Y]⟩
  | true =>
    let t := pick true r
    cases e : B.nested with
    | false =>
      refine Or.inl ⟨by simp [layout, start, e], ?_⟩
      change A.add (X (P.dir 0) (start B true t)) (P.dir 2) = outer B true t
      have st : start B true t = t := by simp [start, e]
      have out : outer B true t = Y (P.dir 0) (P.dir 1) (t + B.u) := by simp [outer, e]
      rw [st, (B.equalCase e).2.2, out]
      exact (A.add_assoc _ _ _).symm.trans
        (congrArg (fun z => A.add z (P.dir 1)) (multipleAdd A (P.dir 0) _ _).symm)
    | true =>
      obtain ⟨_, hi, dir⟩ := B.doubleCase e
      by_cases lt : t < h
      · apply Or.inr
        constructor
        · change X (P.dir 0) (start B true t) = outer B true t
          simp [start, outer, e, lt]
        · change A.add (X (P.dir 0) (start B true t)) (P.dir 2) = X (P.dir 0) t
          rw [dir]
          have w := B.wide
          have key : start B true t + B.u = B.q + t := by
            simp [start, e, lt, farCol] <;> omega
          calc
            _ = X (P.dir 0) (start B true t + B.u) := (multipleAdd A _ _ _).symm
            _ = X (P.dir 0) (B.q + t) := congrArg (X (P.dir 0)) key
            _ = A.add (X (P.dir 0) B.q) (X (P.dir 0) t) := multipleAdd A _ _ _
            _ = _ := by rw [B.wrap, A.zero_add]
      · apply Or.inl
        constructor
        · change X (P.dir 0) (start B true t) = X (P.dir 0) t
          simp [start, e, lt]
        · change A.add (X (P.dir 0) (start B true t)) (P.dir 2) = outer B true t
          simp [start, e, lt, dir, outer, farCol]
          exact (multipleAdd A _ _ _).symm

private theorem baseLab (B : Board A S P h) (p : Bool) (r : Fin h) :
    B.lab ((layout B).base p r) = r := by
  have l : B.lab (X (P.dir 0) (pick p r)) = r :=
    Fin.ext ((B.scalar _).trans (pickProps B.odd p r).2.2)
  rcases ends B p r with ⟨e, _⟩ | ⟨_, e⟩
  · exact (congrArg B.lab e).trans l
  · exact (B.stays p _).symm.trans ((congrArg B.lab e).trans l)

private theorem zB (B : Board A S P h) (r : Fin h) :
    step P 1 ((layout B).z r) = X (P.dir 0) (2 * h + r.val) := by
  simp [step, layout, A.add_assoc, A.add_left_neg, A.add_zero]

private theorem zLab (B : Board A S P h) (r : Fin h) : B.lab ((layout B).z r) = r := by
  exact (B.stays false _).symm.trans ((congrArg B.lab (zB B r)).trans
    (Fin.ext ((B.scalar _).trans (by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]))))

private theorem bandRange (B : Board A S P h) (p : Bool) (r : Fin h)
    (on : (layout B).useBand p r) : start B p (pick p r) + 1 < B.q := by
  let t := pick p r
  change t < width B.nested h at on
  change start B p t + 1 < B.q
  have w := B.wide
  have hh := B.three
  have pt : t % 2 = par p := (pickProps B.odd p r).2.1
  unfold start
  split
  · rename_i eq
    obtain ⟨m, rfl, _⟩ := eq
    exact (farBounds B m (by simpa [width, m] using on) pt).2.1
  · cases e : B.nested <;> simp [width, e] at on <;> omega

private theorem noConsecutive (B : Board A S P h) (p : Bool) {r s : Fin h}
    (hr : (layout B).useBand p r) (hs : (layout B).useBand p s) :
    start B p (pick p r) + 1 ≠ start B p (pick p s) := by
  let t := pick p r
  let v := pick p s
  have tt : t % 2 = par p := (pickProps B.odd p r).2.1
  have vv : v % 2 = par p := (pickProps B.odd p s).2.1
  change t < width B.nested h at hr
  change v < width B.nested h at hs
  change start B p t + 1 ≠ start B p v
  cases p <;> cases m : B.nested <;> simp [start, m, width, par] at hr hs tt vv ⊢ <;> try omega
  have w := B.wide
  obtain ⟨_, hi, _⟩ := B.doubleCase m
  have ft := farBounds B m hr tt
  have fv := farBounds B m hs vv
  by_cases a : t < h <;> by_cases b : v < h <;> simp [a, b, farCol] at * <;> omega

private theorem holes (B : Board A S P h) (p : Bool) :
    ∃ m : Fin h, (∀ r, r ≠ m → (layout B).useBand p r) ∧
      (B.nested = true → ¬ (layout B).useBand p m) := by
  have hh := B.three
  have ho := B.odd
  let m : Fin h := ⟨if p then h - 1 else h - 2, by cases p <;> simp <;> omega⟩
  refine ⟨m, ?_, ?_⟩
  · intro r ne
    have nr : r.val ≠ m.val := fun e => ne (Fin.ext e)
    have lt := r.isLt
    change pick p r < width B.nested h
    unfold pick
    by_cases e : r.val % 2 = par p
    · rw [ite_eq_left e]
      cases B.nested <;> simp [width] <;> omega
    · rw [ite_eq_right e]
      cases p <;> cases B.nested <;> simp [m, par, width] at nr e ⊢ <;> omega
  · intro eq
    change ¬ pick p m < width B.nested h
    cases p <;> simp [m, pick, width, par, eq] <;> first | omega | split <;> omega

private def bit : Bool → Nat
  | false => 0
  | true => 1

private theorem bandPoint (B : Board A S P h) (p : Bool) (r : Fin h) (e : Bool) :
    hpos P (layout B) p (.band r e) = X (P.dir 0) (start B p (pick p r) + bit e) := by
  cases e <;> rfl

private theorem axisPoint (B : Board A S P h) (p : Bool) (r : Fin h) (e : Bool) :
    apos P (layout B) p r e = X (P.dir 0) (pick p r) ∨
      apos P (layout B) p r e = outer B p (pick p r) := by
  rcases ends B p r with ⟨a, b⟩ | ⟨a, b⟩ <;> cases e <;> first
    | exact Or.inl a | exact Or.inr a | exact Or.inl b | exact Or.inr b

private theorem noCross (B : Board A S P h) {r s : Fin h} (e f : Bool)
    (rr : (layout B).useBand false r) (ss : (layout B).useBand true s) :
    apos P (layout B) false r e ≠ apos P (layout B) true s f := by
  let a := P.dir 0
  let b := P.dir 1
  let t := pick false r
  let v := pick true s
  have t0 : t % 2 = 0 := (pickProps B.odd false r).2.1
  have v1 : v % 2 = 1 := (pickProps B.odd true s).2.1
  change t < width B.nested h at rr
  change v < width B.nested h at ss
  have w := B.wide
  have small : t < B.q ∧ v < B.q := by cases m : B.nested <;> simp [width, m] at rr ss <;> omega
  have diff : X a t ≠ X a v := fun eq => by have := B.inj small.1 small.2 eq; omega
  have l : apos P (layout B) false r e = X a t ∨
      apos P (layout B) false r e = Y a b t := axisPoint B false r e
  intro eq
  have k := axisPoint B true s f
  rw [← eq] at k
  change apos P (layout B) false r e = X a v ∨
    apos P (layout B) false r e = outer B true v at k
  cases m : B.nested with
  | false =>
    obtain ⟨lo, hi, _⟩ := B.equalCase m
    simp [width, m] at rr ss
    have yy : Y a b t ≠ Y a b (v + B.u) := fun h' => by
      have := B.inj small.1 (by omega : v + B.u < B.q) (A.add_right_cancel h')
      omega
    simp [outer, m] at k
    rcases l with el | el <;> rcases k with er | er
    · exact diff (el.symm.trans er)
    · exact B.apart t (v + B.u) (el.symm.trans er)
    · exact B.apart v t (er.symm.trans el)
    · exact yy (el.symm.trans er)
  | true =>
    simp [width, m] at rr ss
    have far := farBounds B m ss v1
    have vv : X a t ≠ X a (farCol B.q h B.u v) := fun h' => by
      have := B.inj small.1 (by omega : farCol B.q h B.u v < B.q) h'
      omega
    simp [outer, m] at k
    rcases l with el | el <;> rcases k with er | er
    · exact diff (el.symm.trans er)
    · exact vv (el.symm.trans er)
    · exact B.apart v t (er.symm.trans el)
    · exact B.apart (farCol B.q h B.u v) t (er.symm.trans el)

private theorem packing (B : Board A S P h) : Packing P (layout B) := by
  let N := layout B
  have side (x : Vertex A) (d : Fin 3) (e f : Bool)
      (eq : tip x (P.dir d) e = tip x (P.dir d) f) : e = f := by
    have ne := translateNe A x (P.dir d) (P.nonzero d)
    cases e <;> cases f
    · rfl
    · exact (ne eq).elim
    · exact (ne eq.symm).elim
    · rfl
  have axisLab p r e : B.lab (apos P N p r e) = r := by
    cases e
    · exact baseLab B p r
    · exact (B.stays p _).trans (baseLab B p r)
  have bandBand (p : Bool) (r s : Fin h) (e f : Bool) (hr : N.useBand p r) (hs : N.useBand p s)
      (eq : hpos P N p (.band r e) = hpos P N p (.band s f)) : r = s ∧ e = f := by
    have er := bandRange B p r hr
    have es := bandRange B p s hs
    have ne₁ := noConsecutive B p hr hs
    have ne₂ := noConsecutive B p hs hr
    change hpos P (layout B) p (.band r e) = hpos P (layout B) p (.band s f) at eq
    rw [bandPoint, bandPoint] at eq
    have val := B.inj (by cases e <;> dsimp [bit] <;> omega)
      (by cases f <;> dsimp [bit] <;> omega) eq
    have bits : e = f := by cases e <;> cases f <;> dsimp [bit] at val <;> first | rfl | omega
    rw [bits] at val
    have base : N.base p r = N.base p s :=
      congrArg (X (P.dir 0)) (Nat.add_right_cancel val)
    exact ⟨(baseLab B p r).symm.trans ((congrArg B.lab base).trans (baseLab B p s)), bits⟩
  have bandFibre (p : Bool) (r s : Fin h) (e f : Bool) (hr : N.useBand p r)
      (on : B.nested = true) : hpos P N p (.band r e) ≠ hpos P N p (.fibre s f) := by
    let a := P.dir 0
    let b := P.dir 1
    let n := 2 * h + s.val
    let z := N.z s
    have zb : A.add z b = X a n := zB B s
    have outside (t) : X a t ≠ z := fun eq => B.apart n t
      (zb.symm.trans (congrArg (fun x => A.add x b) eq.symm))
    have oc (t) : X a t ≠ A.add z (P.dir 2) := by
      intro eq
      apply B.apart (n + B.u) t
      calc
        _ = A.add (X a n) (P.dir 2) := by
          rw [(B.doubleCase on).2.2]
          exact multipleAdd A a n B.u
        _ = A.add (A.add z (P.dir 2)) b := by rw [← zb, rectangle]
        _ = _ := congrArg (fun x => A.add x b) eq.symm
    change hpos P (layout B) p (.band r e) ≠ _
    rw [bandPoint]
    cases f with
    | false => exact outside _
    | true =>
      cases p with
      | false => exact oc _
      | true =>
        change X a (start B true (pick true r) + bit e) ≠ A.add z b
        rw [zb]
        have rt := bandRange B true r hr
        have w := B.wide
        have sz := s.isLt
        have ht : pick true r < 2 * h - 2 := by simpa [N, layout, width, on] using hr
        have odd : pick true r % 2 = 1 := (pickProps B.odd true r).2.1
        have far := farBounds B on ht odd
        intro eq
        have vv := B.inj (by cases e <;> dsimp [bit] <;> omega) (by dsimp [n]; omega) eq
        by_cases low : pick true r < h
        · have margin := far.2.2 low
          simp [n, start, on, low] at vv
          omega
        · simp [n, start, on, low] at vv
          cases e <;> dsimp [bit] at vv <;> omega
  constructor
  · intro p v w hv hw eq
    cases v with
    | band r e =>
      cases w with
      | band s f =>
        obtain ⟨rfl, rfl⟩ := bandBand p r s e f hv hw eq
        rfl
      | fibre s f => exact (bandFibre p r s e f hv hw eq).elim
    | fibre r e =>
      cases w with
      | band s f => exact (bandFibre p s r f e hw hv eq.symm).elim
      | fibre s f =>
        have lab (j : Fin h) (b : Bool) : B.lab (hpos P N p (.fibre j b)) = j := by
          cases b
          · exact zLab B j
          · exact (B.stays (!p) _).trans (zLab B j)
        have rs := (lab r e).symm.trans ((congrArg B.lab eq).trans (lab s f))
        subst s
        have ef := side (N.z r) (col (!p)) e f eq
        rw [ef]
  · intro p r e b s f hr hs eq
    have rs := (axisLab p r e).symm.trans ((congrArg B.lab eq).trans (axisLab b s f))
    subst s
    by_cases pb : p = b
    · subst b
      exact ⟨rfl, rfl, side (N.base p r) (col p) e f eq⟩
    cases p <;> cases b <;> first
      | exact (pb rfl).elim
      | exact (noCross B e f hr hs eq).elim
      | exact (noCross B f e hs hr eq.symm).elim

private theorem axisOnBoard (B : Board A S P h) (f : Vertex A → Int)
    (straight : ∀ x, (∀ p t, t < width B.nested h → t % 2 = par p →
      x ≠ X (P.dir 0) t ∧ x ≠ outer B p t) → f x = f (step P 0 x))
    (link : ∀ p t, t < width B.nested h → t % 2 = par p →
      f (X (P.dir 0) t) = f (outer B p t) ∧
      f (X (P.dir 0) (t + 1)) = f (step P 0 (outer B p t))) (x y : Vertex A) : f x = f y := by
  let a := P.dir 0
  let b := P.dir 1
  let xx t := f (X a t)
  let yy t := f (Y a b t)
  have wrap : xx B.q = xx 0 := congrArg f B.wrap
  have wide := B.wide
  have hh := B.three
  have ye {s t} (lt : s < B.q) (rt : t < B.q) (e : Y a b s = Y a b t) : s = t :=
    B.inj lt rt (A.add_right_cancel e)
  have all (t : Nat) (ht : t < B.q) : xx t = xx 0 ∧ yy t = xx 0 := by
    cases mode : B.nested with
    | false =>
      obtain ⟨lo, hi, _⟩ := B.equalCase mode
      refine equalRails xx yy hh lo hi wrap ?_ ?_ ?_ t ht
      · intro v hv
        by_cases ev : v % 2 = 0
        · simpa [ev, xx, yy, outer, step, ynext, a, b] using
            link false v (by simpa [width, mode] using hv) ev
        · simpa [ev, xx, yy, outer, mode, step, ynext, a, b] using
            link true v (by simpa [width, mode] using hv) (by change v % 2 = 1; omega)
      · intro v vlo vh
        apply straight (X a v)
        intro p i ih _
        have ib : i < 2 * h - 1 := by simpa [width, mode] using ih
        refine ⟨fun e => by have := B.inj vh (by omega : i < B.q) e; omega, ?_⟩
        cases p with
        | false => exact B.apart _ _
        | true => simpa [outer, mode, a, b] using B.apart v (i + B.u)
      · intro v vh no
        change f (Y a b v) = f (Y a b (v + 1))
        rw [← ynext]
        apply straight
        intro p i ih parI
        have ib : i < 2 * h - 1 := by simpa [width, mode] using ih
        refine ⟨(B.apart i v).symm, ?_⟩
        have neq := no i ib
        cases p with
        | false =>
          change i % 2 = 0 at parI
          rw [ite_eq_left parI] at neq
          exact fun e => neq (ye vh (by omega : i < B.q) e).symm
        | true =>
          change i % 2 = 1 at parI
          rw [ite_eq_right (by omega : i % 2 ≠ 0)] at neq
          simp only [outer, mode, ↓reduceIte]
          exact fun e => neq (ye vh (by omega : i + B.u < B.q) e).symm
    | true =>
      refine alignedRails xx yy (farCol B.q h B.u) hh (by omega) wrap
        (fun v hv ho => ⟨(farBounds B mode hv ho).1,
          Nat.lt_trans (Nat.lt_succ_self _) (farBounds B mode hv ho).2.1⟩) ?_ ?_ ?_ ?_ t ht
      · intro v hv ev
        simpa [xx, yy, outer, step, ynext, a, b] using
          link false v (by simpa [width, mode] using hv) ev
      · intro v hv od
        have edge := link true v (by simpa [width, mode] using hv) od
        simp only [outer, mode, ↓reduceIte] at edge
        exact edge
      · intro v vlo vh no
        apply straight (X a v)
        intro p i ih parI
        have ib : i < 2 * h - 2 := by simpa [width, mode] using ih
        refine ⟨fun e => by have := B.inj vh (by omega : i < B.q) e; omega, ?_⟩
        cases p with
        | false => exact B.apart _ _
        | true =>
          have eb := farBounds B mode ib parI
          simp only [outer, mode, ↓reduceIte]
          exact fun e => no i ib parI (B.inj vh (by omega) e).symm
      · intro v vh no
        change f (Y a b v) = f (Y a b (v + 1))
        rw [← ynext]
        apply straight
        intro p i ih parI
        have ib : i < 2 * h - 2 := by simpa [width, mode] using ih
        refine ⟨(B.apart i v).symm, ?_⟩
        cases p with
        | false =>
          intro e
          have ev := ye vh (by omega : i < B.q) e
          exact no (ev.symm ▸ ib) (ev.symm ▸ parI)
        | true => simpa [outer, mode, a, b] using (B.apart (farCol B.q h B.u i) v).symm
  have value (z) : f z = xx 0 := by
    obtain ⟨t, ht, e | e⟩ := B.cover z
    · exact (congrArg f e).trans (all t ht).1
    · exact (congrArg f e).trans (all t ht).2
  exact (value x).trans (value y).symm

private theorem constantHorizontal (B : Board A S P h) (p : Bool) (f : Vertex A → Int)
    (small : ∀ x, f x = 0 ∨ f x = 1) (H : Horizontal P (layout B) p f) (x y : Vertex A) :
    f x = f y := by
  let N := layout B
  let a := P.dir 0
  let b := P.dir 1
  let c := P.dir 2
  have hp : 0 < h := by have := B.three; omega
  obtain ⟨hole, used, missing⟩ := holes B p
  have fixed := restoreHorizontal P N (packing B) p hp B.odd B.lab B.along B.stays
    (fun d r _ => baseLab B d r) (fun r _ => zLab B r) (fun e => ⟨hole, missing e⟩) f small H
  have same {v w : Vertex A} (eq : B.lab v = B.lab w) : f v = f w := by
    cases p with
    | false => exact throughCoset f fixed ((B.same v w).mp eq)
    | true =>
      have under {z t : Vertex A} (e : InSameCoset A b z t) (sub : InDirection A c b) :
          f z = f t := by
        obtain ⟨g, hg, eg⟩ := e
        exact throughCoset f fixed ⟨g, directionTrans sub hg, eg⟩
      cases mode : B.nested with
      | false => exact under ((B.same v w).mp eq) (B.equalSub mode)
      | true =>
        let r := B.lab v
        let z := N.z r
        have cross : f z = f (A.add z b) := (H.inside r mode).1
        have reach (t) (ht : B.lab t = r) : f z = f t := by
          obtain ⟨g, hg, eg⟩ := (B.same z t).mp ((zLab B r).trans ht.symm)
          obtain ⟨n, rfl⟩ := represented hg
          rw [← eg]
          have alongB (k : Nat) : f z = f (A.add z (multiple A b k)) := by
            induction k using Nat.strongRecOn with
            | ind k ih =>
              by_cases zero : k = 0
              · simp [zero, multiple, A.add_zero]
              by_cases one : k = 1
              · simpa [one, multiple, A.zero_add] using cross
              have old := ih (k - 2) (by omega)
              apply old.trans
              apply throughCoset f fixed
              exact ⟨A.add b b, B.doubleSub, by
                rw [A.add_assoc, show A.add b b = multiple A b 2 by simp [multiple, A.zero_add],
                  ← multipleAdd, show k - 2 + 2 = k by omega]⟩
          exact alongB n
        exact (reach v rfl).symm.trans (reach w eq.symm)
  let v (r : Fin h) := X a r.val
  have lab (r : Fin h) : B.lab (v r) = r :=
    Fin.ext ((B.scalar _).trans (Nat.mod_eq_of_lt r.isLt))
  have go (r : Fin h) (ne : r ≠ hole) : f (v r) = f (v (cycNext hp r)) := by
    calc
      _ = f (N.base p r) := same ((lab r).trans (baseLab B p r).symm)
      _ = f (step P 0 (N.base p r)) := (H.across r (used r ne)).1
      _ = _ := same ((B.along _).trans
        ((congrArg (cycNext hp) (baseLab B p r)).trans (lab _).symm))
  exact (same (v := x) (lab (B.lab x)).symm).trans
    ((cutPath hp (fun r => f (v r)) hole go (B.lab x) (B.lab y)).trans (same (lab (B.lab y))))

private theorem boardDecomposition (B : Board A S P h) : HasThreeHamiltonDecomp A S := by
  classical
  let N := layout B
  obtain ⟨F, free, put⟩ := layoutFactors P N (packing B)
  apply F.toDecomp A.order_pos
  intro k x y
  let f (z : Vertex A) : Int := if Walk (F.edge k) x z then 1 else 0
  have small z : f z = 0 ∨ f z = 1 := by dsimp only [f]; split <;> simp
  have inv {v w : Vertex A} (e : F.edge k v w) : f v = f w := by
    have he : Walk (F.edge k) x v ↔ Walk (F.edge k) x w :=
      ⟨fun q => .join q (.edge e), fun q => .join q (.back (.edge e))⟩
    simp only [f, he]
  have horizontal (p : Bool) (ek : k = col p) : f x = f y := by
    have keep {v w} (e : F.edge (col p) v w) := inv (ek.symm ▸ e)
    refine constantHorizontal B p f small ?_ x y
    constructor
    · intro z no
      apply Eq.symm
      apply keep
      apply free
      intro t ht hit
      obtain ⟨e, et, hx⟩ := (htouch P N p t z).mp hit
      exact no e (et.symm ▸ ht) hx.symm
    · intro r hr
      let z := N.base p r
      have edges (v : Vertex A) (e : v = z ∨ v = step P (col p) z) : f v = f (step P 0 v) :=
        keep (show Own P F (col p) 0 v from put (.band p r) hr 0 v (Or.inl ⟨rfl, e⟩))
      exact ⟨edges z (Or.inl rfl), (edges _ (Or.inr rfl)).trans (congrArg f (rectangle A ..))⟩
    · intro r hr
      let z := N.z r
      have edges (v : Vertex A) (e : v = z ∨ v = step P (col p) z) :
          f v = f (step P (col (!p)) v) := by
        apply keep
        cases p with
        | false => exact put (.fibre r) hr 2 v (Or.inr ⟨rfl, e⟩)
        | true => exact put (.fibre r) hr 1 v (Or.inl ⟨rfl, e⟩)
      exact ⟨edges z (Or.inl rfl), (edges _ (Or.inr rfl)).trans (congrArg f (rectangle A ..))⟩
  have axial (ek : k = 0) : f x = f y := by
    have keep {v w} (e : F.edge 0 v w) := inv (ek.symm ▸ e)
    refine axisOnBoard B f ?_ ?_ x y
    · intro z no
      apply keep
      apply free
      intro t ht hit
      obtain ⟨p, r, e, rfl, he⟩ := (atouch P N t z).mp hit
      have avoid := no p (pick p r) ht (pickProps B.odd p r).2.1
      rcases axisPoint B p r e with a | b
      · exact avoid.1 (he.trans a)
      · exact avoid.2 (he.trans b)
    · intro p t ht parT
      have hp : 0 < h := by have := B.three; omega
      let r := resid hp t
      have bound : t < 2 * h := by cases m : B.nested <;> simp [width, m] at ht <;> omega
      have et : pick p r = t := pickAt hp B.odd p bound parT
      have use : N.useBand p r := by change pick p r < width B.nested h; rwa [et]
      let z := N.base p r
      have pair (v : Vertex A) (ev : v = z ∨ v = step P 0 z) : f v = f (step P (col p) v) := by
        apply keep
        have e := put (.band p r) use (col p) v (Or.inr ⟨rfl, ev⟩)
        cases p <;> exact e
      have p₁ := pair z (Or.inl rfl)
      have p₂ := (pair (step P 0 z) (Or.inr rfl)).trans
        (congrArg f (rectangle A z (P.dir 0) (P.dir (col p))))
      have info := ends B p r
      dsimp only at info
      change (z = X (P.dir 0) (pick p r) ∧ step P (col p) z = outer B p (pick p r)) ∨
        (z = outer B p (pick p r) ∧ step P (col p) z = X (P.dir 0) (pick p r)) at info
      rw [et] at info
      rcases info with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨(congrArg f a).symm.trans (p₁.trans (congrArg f b)),
          (congrArg (fun v => f (step P 0 v)) a).symm.trans
            (p₂.trans (congrArg (fun v => f (step P 0 v)) b))⟩
      · exact ⟨(congrArg f b).symm.trans (p₁.symm.trans (congrArg f a)),
          (congrArg (fun v => f (step P 0 v)) b).symm.trans
            (p₂.symm.trans (congrArg (fun v => f (step P 0 v)) a))⟩
  have equal : f x = f y := (finThree k).elim axial
    (fun cases' => cases'.elim (horizontal false) (horizontal true))
  by_cases ok : Walk (F.edge k) x y
  · exact ok
  · have self : Walk (F.edge k) x x := .stay x
    simp [f, self, ok] at equal

private theorem countIndex {s : Vertex A} {h m : Nat} (idx : DirectionIndex A s h)
    (mp : 0 < m) (mz : multiple A s m = A.zero)
    (least : ∀ k, (0 < k ∧ multiple A s k = A.zero) → m ≤ k) : h * m = A.order := by
  obtain ⟨lab, onto, same⟩ := idx
  let rep (i : Fin h) := Classical.choose (onto i)
  have sec (i : Fin h) : lab (rep i) = i := Classical.choose_spec (onto i)
  let atPos (i : Fin h) (j : Fin m) := A.add (rep i) (multiple A s j.val)
  have label (i : Fin h) (j : Fin m) : lab (atPos i j) = i :=
    ((same (rep i) (atPos i j)).mpr
      ⟨_, directionMultiple (directionSelf A s) j.val, rfl⟩).symm.trans (sec i)
  let row (x : Fin (h * m)) : Fin h :=
    ⟨x.val / m, (Nat.div_lt_iff_lt_mul mp).mpr x.isLt⟩
  let column (x : Fin (h * m)) : Fin m := ⟨x.val % m, Nat.mod_lt _ mp⟩
  apply tbFinSize (fun x : Fin (h * m) => atPos (row x) (column x))
  constructor
  · intro x y e
    have er := (label (row x) (column x)).symm.trans
      ((congrArg lab e).trans (label (row y) (column y)))
    change A.add (rep (row x)) (multiple A s (column x).val) =
      A.add (rep (row y)) (multiple A s (column y).val) at e
    rw [er] at e
    have ec : column x = column y := multipleInjective least (A.add_left_cancel e)
    apply Fin.ext
    calc
      x.val = m * (row x).val + (column x).val := (Nat.div_add_mod _ _).symm
      _ = m * (row y).val + (column y).val := by rw [er, ec]
      _ = y.val := Nat.div_add_mod _ _
  · intro y
    let i := lab y
    obtain ⟨z, hz, hy⟩ := (same (rep i) y).mp (sec i)
    obtain ⟨j, ej⟩ := (directionRepresentatives mp mz z).mp hz
    have bound : j.val + i.val * m < h * m := calc
      j.val + i.val * m < m + i.val * m := Nat.add_lt_add_right j.isLt _
      _ = (i.val + 1) * m := by rw [Nat.succ_mul, Nat.add_comm]
      _ ≤ h * m := Nat.mul_le_mul_right m i.isLt
    let x : Fin (h * m) := ⟨j.val + i.val * m, bound⟩
    have er : row x = i := Fin.ext (by
      change (j.val + i.val * m) / m = i.val
      rw [Nat.add_mul_div_right _ _ mp, Nat.div_eq_of_lt j.isLt, Nat.zero_add])
    have ec : column x = j := Fin.ext (by
      change (j.val + i.val * m) % m = j.val
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt])
    refine ⟨x, ?_⟩
    change atPos (row x) (column x) = y
    rw [er, ec]
    exact (congrArg (A.add (rep i)) ej.symm).trans hy

theorem directionIndex_dvd_order {s : Vertex A} {d : Nat} (i : DirectionIndex A s d) :
    d ∣ A.order := by
  obtain ⟨p, ⟨hp, hz⟩, hm⟩ := periodExists A s
  exact ⟨p, (countIndex i hp hz hm).symm⟩

private theorem twoRows {a b : Vertex A} (ia : DirectionIndex A a 2) (out : ¬ InDirection A a b)
    {q : Nat} (qp : 0 < q) (zero : X a q = A.zero) :
    (∀ t u, X a t ≠ Y a b u) ∧
    ∀ x, ∃ t, t < q ∧ (x = X a t ∨ x = Y a b t) := by
  obtain ⟨lab, _, same⟩ := ia
  have diff : lab A.zero ≠ lab b := fun e => out (cosetZero.mp ((same ..).mp e))
  have xv (t) : lab (X a t) = lab A.zero :=
    ((same ..).mpr (cosetZero.mpr (directionMultiple (directionSelf A a) t))).symm
  have yv (t) : lab (Y a b t) = lab b := by
    apply (same ..).mpr
    apply cosetSymm
    exact ⟨_, directionMultiple (directionSelf A a) t, A.add_comm ..⟩
  refine ⟨fun t u e => diff ((xv t).symm.trans ((congrArg lab e).trans (yv u))), ?_⟩
  intro x
  have exh : ∀ i j k : Fin 2, i ≠ j → k = i ∨ k = j := by decide
  rcases exh _ _ (lab x) diff with e | e
  · obtain ⟨t, et⟩ := (directionRepresentatives qp zero x).mp (cosetZero.mp ((same ..).mp e.symm))
    exact ⟨t.val, t.isLt, Or.inl et⟩
  · obtain ⟨v, hv, ev⟩ := (same ..).mp e.symm
    obtain ⟨t, et⟩ := (directionRepresentatives qp zero v).mp hv
    exact ⟨t.val, t.isLt, Or.inr (ev.symm.trans ((congrArg (A.add b) et).trans (A.add_comm ..)))⟩

private theorem twiceBound {h t : Nat} (ht : 0 < t) (dvd : h ∣ t) :
    t = h ∨ 2 * h ≤ t := by
  obtain ⟨k, rfl⟩ := dvd
  cases k with
  | zero => simp at ht
  | succ k =>
    cases k with
    | zero => simp
    | succ k =>
      apply Or.inr
      rw [Nat.mul_comm 2 h]
      exact Nat.mul_le_mul_left h (by omega)

private theorem chooseOffset (a b c : Vertex A) {q h : Nat} (_hh : 3 ≤ h) (_hq : 7 * h ≤ q)
    (zq : X a q = A.zero) (periodH : h ∣ q)
    (cc : c ≠ A.neg c) (bb : b ≠ A.neg b) (cb : c ≠ b) (cn : c ≠ A.neg b)
    (offset : ∀ e : Bool, ∃ n, n < q ∧ signed (A := A) e c = Y a b n ∧ h ∣ n) :
    ∃ e : Bool, ∃ u, 2 * h ≤ u ∧ u + 2 * h ≤ q ∧ signed (A := A) e c = Y a b u := by
  obtain ⟨t, ht, et, dt⟩ := offset false
  obtain ⟨v, hv, ev, dv⟩ := offset true
  change c = Y a b t at et
  change A.neg c = Y a b v at ev
  have pt : 0 < t := by
    by_cases eq : t = 0
    · exact (cb (by simpa [Y, X, eq, multiple, A.zero_add] using et)).elim
    · omega
  have pv : 0 < v := by
    by_cases eq : v = 0
    · have zz : A.neg c = b := by simpa [Y, X, eq, multiple, A.zero_add] using ev
      exact (cn (by simpa only [A.neg_neg] using congrArg A.neg zz)).elim
    · omega
  have edge {s : Nat} (pos : 0 < s) (lt : s < q) (ds : h ∣ s) :
      (2 * h ≤ s ∧ s + 2 * h ≤ q) ∨ s = h ∨ s = q - h := by
    have l := twiceBound pos ds
    have r := twiceBound (by omega : 0 < q - s) (Nat.dvd_sub periodH ds)
    omega
  rcases edge pt ht dt with l | l
  · exact ⟨false, t, l.1, l.2, et⟩
  rcases edge pv hv dv with r | r
  · exact ⟨true, v, r.1, r.2, ev⟩
  have distinct : t ≠ v := fun eq => cc (et.trans ((congrArg (Y a b) eq).trans ev.symm))
  have sum : t + v = q := by omega
  have zero : A.add b b = A.zero := calc
    _ = A.add (X a q) (A.add b b) := by rw [zq, A.zero_add]
    _ = A.add (Y a b t) (Y a b v) := by
      unfold Y X
      rw [← sum, multipleAdd]
      ac_rfl
    _ = _ := by rw [← et, ← ev, A.add_right_neg]
  exact (bb (A.add_left_cancel (zero.trans (A.add_right_neg b).symm))).elim

private theorem signedIdx {s : Vertex A} {d : Nat} (idx : DirectionIndex A s d) (e : Bool) :
    DirectionIndex A (signed (A := A) e s) d := by
  obtain ⟨l, o, k⟩ := idx
  exact ⟨l, o, fun x y => (k x y).trans (sameSigned e s x y).symm⟩

private def perm3 (i j k t : Fin 3) := if t = 0 then i else if t = 1 then j else k

private def reorder (P : Triple A S) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Triple A S where
  dir t := P.dir (perm3 i j k t)
  injective := by
    have yes : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
        ∀ x y, perm3 a b c x = perm3 a b c y → x = y := by decide
    exact fun {x y} e => yes i j k ij ik jk x y (P.injective e)
  opposite _ _ := P.opposite _ _
  support v := by
    rw [P.support]
    constructor
    · rintro ⟨r, er⟩
      have all : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∀ r, ∃ t, perm3 a b c t = r := by decide
      obtain ⟨t, et⟩ := all i j k ij ik jk r
      exact ⟨t, et.symm ▸ er⟩
    · rintro ⟨t, et⟩
      exact ⟨_, et⟩

private theorem normalized (B : AlspachSixReg.ClassicalInvFreeBaselines)
    (cyc : ZeroInv.CyclicGroup A) (P : Triple A S) {h : Nat} (m : Bool)
    (ia : DirectionIndex A (P.dir 0) 2) (ib : DirectionIndex A (P.dir 1) h)
    (ic : DirectionIndex A (P.dir 2) (if m then 2 * h else h))
    (hh : 3 ≤ h) (odd : h % 2 = 1) : HasThreeHamiltonDecomp A S := by
  classical
  let a := P.dir 0
  let b := P.dir 1
  let c := P.dir 2
  have inside : InDirection A b c := (containment cyc ib ic).mpr (by
    cases m <;> first | exact Nat.dvd_refl _ | exact Nat.dvd_mul_left h 2)
  have outside : ¬ InDirection A a b := fun e =>
    (by omega : ¬ 2 ∣ h) ((containment cyc ia ib).mp e)
  have coprime : Nat.gcd h 2 = 1 := by rw [Nat.gcd_comm, Nat.gcd_rec, odd] <;> decide
  obtain ⟨C⟩ := cosetChartExists A b a (coprimeSpan cyc ib ia coprime)
  have sz := indexUnique C.index ib
  let l (x : Vertex A) : Fin h := Fin.cast sz (C.label x)
  have same (x y) : l x = l y ↔ InSameCoset A b x y := by
    constructor
    · intro e
      have valEq := congrArg Fin.val e
      exact (C.same x y).mp (Fin.ext valEq)
    · exact fun e => congrArg (Fin.cast sz) ((C.same x y).mpr e)
  have scalar (k) : (l (X a k)).val = k % h :=
    (C.scalar k).trans (congrArg (fun n => k % n) sz)
  have stable {v : Vertex A} (hv : InDirection A b v) (x : Vertex A) : l (A.add x v) = l x :=
    ((same x _).mpr ⟨v, hv, rfl⟩).symm
  obtain ⟨q, ⟨qp, zq⟩, min⟩ := periodExists A a
  obtain ⟨mb, ⟨bp, zb⟩, bm⟩ := periodExists A b
  have qa : 2 * q = A.order := countIndex ia qp zq min
  have qb : h * mb = A.order := countIndex ib bp zb bm
  by_cases small : mb ≤ 16
  · obtain ⟨i, er⟩ := (P.support a).mpr ⟨0, Or.inl rfl⟩
    apply smallCyclicComplement S B a b ⟨i, er⟩ (by simpa only [er] using P.free i)
      bp small zb
    intro r ep en
    obtain ⟨d, e | e⟩ := (P.support _).mp ⟨r, rfl⟩
    · rcases finThree d with v | v | v
      · exact (ep (e.trans (congrArg P.dir v))).elim
      · exact (e.trans (congrArg P.dir v)).symm ▸ directionSelf A b
      · exact (e.trans (congrArg P.dir v)).symm ▸ inside
    · rcases finThree d with v | v | v
      · exact (en (e.trans (congrArg (fun t => A.neg (P.dir t)) v))).elim
      · exact (e.trans (congrArg (fun t => A.neg (P.dir t)) v)).symm ▸ directionNeg (directionSelf A b)
      · exact (e.trans (congrArg (fun t => A.neg (P.dir t)) v)).symm ▸ directionNeg inside
  have wide : 7 * h ≤ q := by
    have e := Nat.mul_le_mul_left h (show 17 ≤ mb by omega)
    rw [qb, ← qa] at e
    omega
  have per : h ∣ q := Nat.dvd_of_mod_eq_zero ((scalar q).symm.trans
    ((congrArg (fun x => (l x).val) zq).trans C.atZero))
  obtain ⟨apart, cover⟩ := twoRows ia outside qp zq
  have posIn (e : Bool) : InDirection A b (signed (A := A) e c) := by
    cases e with
    | false => exact inside
    | true => exact directionNeg inside
  have signedChoice : ∃ e : Bool, ∃ u : Nat,
      (m = false → 2 * h ≤ u ∧ u + 2 * h ≤ q ∧ signed (A := A) e c = Y a b u) ∧
      (m = true → h ≤ u ∧ 2 * u ≤ q ∧ signed (A := A) e c = X a u) := by
    cases mode : m with
    | false =>
      have ix : DirectionIndex A c h := by simpa [mode] using ic
      have off (e : Bool) : ¬ InDirection A a (signed (A := A) e c) := fun ht =>
        (by omega : ¬ 2 ∣ h) ((containment cyc ia (signedIdx ix e)).mp ht)
      have candidates (e : Bool) : ∃ n, n < q ∧ signed (A := A) e c = Y a b n ∧ h ∣ n := by
        obtain ⟨n, hn, hit | hit⟩ := cover (signed (A := A) e c)
        · exact (off e (hit.symm ▸ directionMultiple (directionSelf A a) n)).elim
        · refine ⟨n, hn, hit, Nat.dvd_of_mod_eq_zero ?_⟩
          have k := (same ..).mpr (cosetZero.mpr (posIn e))
          rw [hit] at k
          exact (scalar n).symm.trans ((congrArg Fin.val (stable (directionSelf A b) (X a n))).symm.trans
            ((congrArg Fin.val k).symm.trans C.atZero))
      obtain ⟨e, u, lo, hi, eq⟩ := chooseOffset a b c hh wide zq per (P.opposite 2 2)
        (P.opposite 1 1) (fun v => (by decide : (2 : Fin 3) ≠ 1) (P.injective v))
        (P.opposite 2 1) candidates
      exact ⟨e, u, fun _ => ⟨lo, hi, eq⟩, fun e => nomatch e⟩
    | true =>
      have ix : DirectionIndex A c (2 * h) := by simpa [mode] using ic
      have inK := (containment cyc ia ix).mpr (Nat.dvd_mul_right 2 h)
      obtain ⟨j, ej⟩ := (directionRepresentatives qp zq c).mp inK
      let t := j.val
      have ht : t < q := j.isLt
      have nt : t ≠ 0 := by
        intro eq
        apply P.nonzero 2
        change c = X a t at ej
        rwa [eq] at ej
      have rem : h ∣ t := Nat.dvd_of_mod_eq_zero ((scalar t).symm.trans
        ((congrArg (fun x => (l x).val) ej).symm.trans
          ((congrArg Fin.val ((same ..).mpr (cosetZero.mpr inside))).symm.trans C.atZero)))
      by_cases close : 2 * t ≤ q
      · exact ⟨false, t, (fun e => nomatch e), fun _ =>
          ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero nt) rem, close, ej⟩⟩
      · refine ⟨true, q - t, (fun e => nomatch e), fun _ =>
          ⟨Nat.le_of_dvd (by omega) (Nat.dvd_sub per rem), by omega, ?_⟩⟩
        change A.neg c = multiple A a (q - t)
        apply A.add_left_cancel (x := c)
        rw [A.add_right_neg, ej, ← multipleAdd,
          show j.val + (q - t) = q by change t + (q - t) = q; omega, zq]
  obtain ⟨e, u, low, high⟩ := signedChoice
  let T := P.resign (fun i => if i = 2 then e else false)
  have it : DirectionIndex A (T.dir 2) (if m then 2 * h else h) := signedIdx ic e
  apply boardDecomposition (P := T) (h := h)
  refine
    { three := hh
      odd := odd
      q := q
      u := u
      nested := m
      wide := wide
      wrap := zq
      inj := ?_
      apart := apart
      cover := cover
      equalCase := low
      doubleCase := high
      lab := l
      same := same
      scalar := scalar
      along := ?_
      stays := ?_
      equalSub := ?_
      doubleSub := ?_ }
  · intro i j hi hj eq
    exact congrArg Fin.val (@multipleInjective A a q min ⟨i, hi⟩ ⟨j, hj⟩ eq)
  · intro x
    apply Fin.ext
    change (C.label (A.add x a)).val = ((C.label x).val + 1) % h
    simp only [C.plus, C.atGen, sz, Nat.mod_eq_of_lt (by omega : 1 < h)]
  · intro p x
    cases p with
    | false => exact stable (directionSelf A b) x
    | true => exact stable (posIn e) x
  · intro hm
    apply (containment cyc it ib).mpr
    simp [hm]
  · apply (double_mem_iff_index_dvd cyc it ib).mpr
    cases m <;> first | exact Nat.dvd_refl _ | exact Nat.dvd_mul_left h 2

private theorem complementStep (D : Directions A S) {u i : Fin 3} (ui : u ≠ i)
    {x y : Vertex A} (hx : ComplementMember A S (D.dir i) x)
    (hy : InDirection A (D.dir u) y) : ComplementMember A S (D.dir i) (A.add x y) := by
  obtain ⟨r, hr⟩ := D.named u
  obtain ⟨n, rfl⟩ := represented hy
  clear hy
  have sep := D.distinct u i ui
  induction n with
  | zero => simpa only [multiple, A.add_zero] using hx
  | succ n ih =>
    have edge := ComplementMember.step r ih (fun e => sep.1 (hr.symm.trans e))
      (fun e => sep.2 (hr.symm.trans e))
    simpa only [multiple, hr, A.add_assoc] using edge

private theorem main (B : AlspachSixReg.ClassicalInvFreeBaselines)
    (cyc : ZeroInv.CyclicGroup A) (D : Directions A S) (i : Fin 3)
    (ia : DirectionIndex A (D.dir i) 2) : HasThreeHamiltonDecomp A S := by
  classical
  obtain ⟨g, gen⟩ := generatorExists cyc
  have charts (d : Fin 3) := cosetChartExists A (D.dir d) g (fun x =>
    ⟨A.zero, x, directionZero A _, gen x, (A.zero_add x).symm⟩)
  let C d := Classical.choice (charts d)
  let I d := (C d).size
  have index (d) : DirectionIndex A (D.dir d) (I d) := (C d).index
  obtain ⟨j, k, ij, ik, jk, ord⟩ : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ I j ≤ I k := by
    obtain ⟨j, k, u, v, w⟩ := (by decide :
      ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k) i
    by_cases e : I j ≤ I k
    · exact ⟨j, k, u, v, w, e⟩
    · exact ⟨k, j, v, u, w.symm, by omega⟩
  let P := reorder (triple D) ij ik jk
  let b := I j
  let c := I k
  have ib : DirectionIndex A (P.dir 1) b := index j
  have ic : DirectionIndex A (P.dir 2) c := index k
  have aa : DirectionIndex A (P.dir 0) 2 := ia
  have bp : 0 < b := (C j).pos
  by_cases solved : HasThreeHamiltonDecomp A S
  · exact solved
  have even : A.order % 2 = 0 := by
    have ne : A.order % 2 ≠ 1 := fun e => solved (B.wlk09 A S P.free e)
    omega
  have cop : 1 < Nat.gcd b c := by
    have pos := Nat.gcd_pos_of_pos_left c bp
    apply Nat.lt_of_not_ge
    intro le
    have all := coprimeSpan cyc ib ic (by omega : Nat.gcd b c = 1)
    apply solved
    apply B.westlund12 A S (D.dir i) P.free (D.named i) ia
    intro x
    obtain ⟨v, w, hv, hw, rfl⟩ := all x
    have h₁ := complementStep D ij.symm (x := A.zero) (.zero) hv
    rw [A.zero_add] at h₁
    exact complementStep D ik.symm h₁ hw
  have odd : ¬ 2 ∣ Nat.gcd b c := by
    intro e
    have hb := (containment cyc aa ib).mpr (Nat.dvd_trans e (Nat.gcd_dvd_left b c))
    have hc := (containment cyc aa ic).mpr (Nat.dvd_trans e (Nat.gcd_dvd_right b c))
    have all : ∀ x, InDirection A (P.dir 0) x := by
      apply generatedClosure S (InDirection A (P.dir 0)) (directionZero A _)
      intro x r hx
      apply directionAdd hx
      have allD (t : Fin 3) : InDirection A (P.dir 0) (P.dir t) :=
        (finThree t).elim (fun eq => eq.symm ▸ directionSelf A _) (fun h =>
          h.elim (fun eq => eq.symm ▸ hb) (fun eq => eq.symm ▸ hc))
      obtain ⟨t, ht | ht⟩ := (P.support _).mp ⟨r, rfl⟩
      · exact ht.symm ▸ allD t
      · exact ht.symm ▸ directionNeg (allD t)
    exact solved (B.dean06 A S _ P.free (D.named i) all)
  have blocked (big : 4 ≤ c) : c ∣ 4 ∨ c ∣ 2 * b := by
    by_cases firstD : c ∣ 4
    · exact Or.inl firstD
    by_cases nextD : c ∣ 2 * b
    · exact Or.inr nextD
    exfalso
    apply solved
    apply B.westlund14 A S (P.dir 2) c P.free even (D.named k) ic big
    intro z hz ep en
    have n₀ : ¬ InDirection A (P.dir 2) (A.add (P.dir 0) (P.dir 0)) :=
      fun e => firstD ((double_mem_iff_index_dvd cyc ic aa).mp e)
    have n₁ : ¬ InDirection A (P.dir 2) (A.add (P.dir 1) (P.dir 1)) :=
      fun e => nextD ((double_mem_iff_index_dvd cyc ic ib).mp e)
    have nz (t : Fin 3) (ne : t ≠ 2) :
        ¬ InDirection A (P.dir 2) (A.add (P.dir t) (P.dir t)) := by
      rcases finThree t with rfl | rfl | eq
      · exact n₀
      · exact n₁
      · exact (ne eq).elim
    obtain ⟨t, ht | ht⟩ := (P.support z).mp hz
    · exact ht.symm ▸ nz t (fun e => ep (ht.trans (congrArg P.dir e)))
    · intro hit
      apply nz t (fun e => en (ht.trans (congrArg (fun t => A.neg (P.dir t)) e)))
      simpa only [ht, A.neg_add, A.neg_neg] using directionNeg hit
  obtain ⟨lo, parity, e | e⟩ := gcdTwoIndices (b := b) (c := c) bp ord cop odd blocked
  · rw [e] at ic
    exact normalized B cyc P false aa ib ic lo parity
  · rw [e] at ic
    exact normalized B cyc P true aa ib ic lo parity

end GcdTwo

theorem section4_circulant_gcd2
    (B : SectionFour.ClassicalInvFreeBaselines)
    (A : FinAbelianGroup) (S : SixRegCayley A)
    (hcyc : ZeroInv.CyclicGroup A)
    (D : ZeroInv.Directions A S) (i : Fin 3)
    (hidx2 : SectionFour.DirectionIndex A (D.dir i) 2) :
    HasThreeHamiltonDecomp A S :=
  GcdTwo.main B hcyc D i hidx2

end AlspachSixReg
