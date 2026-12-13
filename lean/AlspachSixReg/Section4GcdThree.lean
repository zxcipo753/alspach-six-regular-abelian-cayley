import AlspachSixReg.Section4ThreeSheet

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

/- At orders divisible by twelve and at least thirty-six, sign the jumps and
   place the seven squares at 0, 1, 12, 13, 24, 25 and 26. Summing the change
   of a component indicator on each original cycle proves connectivity.
   Elaboration of this file awaits the Colab build. -/

namespace AlspachSixReg

namespace GcdThree

open SectionFour
open ZeroInv (Directions Walk)
open ZeroInv.Closure (Factors initial directionSquare)

variable {A : FinAbelianGroup} {S : SixRegCayley A}

private theorem member {s x : Vertex A} :
    ZeroInv.CyclicMember A s x ↔ InDirection A s x := by
  constructor
  · intro h
    induction h with
    | zero => exact directionZero A s
    | generator => exact directionSelf A s
    | plus _ _ ih jh => exact directionAdd ih jh
    | minus _ ih => exact directionNeg ih
  · rintro ⟨p, q, rfl⟩
    have mul (k : Nat) : ZeroInv.CyclicMember A s (multiple A s k) := by
      induction k with
      | zero => exact .zero
      | succ k ih => exact .plus ih .generator
    exact .plus (mul p) (.minus (mul q))

private def triple (D : Directions A S) : Triple A S where
  dir := D.dir
  injective := fun {i j} e => Classical.byContradiction fun h => (D.distinct i j h).1 e
  opposite := by
    intro i j
    by_cases h : i = j
    · subst j
      intro e
      obtain ⟨r, hr⟩ := D.named i
      exact D.free i ((A.isInvolution_iff_neg _).mpr
        ⟨fun h0 => S.gens_ne_zero r (hr.trans h0), e.symm⟩)
    · exact (D.distinct i j h).2
  support := by
    intro x
    constructor
    · rintro ⟨r, rfl⟩
      exact D.cover r
    · rintro ⟨i, e | e⟩
      · exact e.symm ▸ D.named i
      · obtain ⟨r, hr⟩ := D.named i
        obtain ⟨j, hj⟩ := S.gens_neg_closed r
        exact ⟨j, hj.symm.trans ((congrArg A.neg hr).trans e.symm)⟩

private def directions (P : Triple A S) : Directions A S where
  dir := P.dir
  named i := (P.support _).mpr ⟨i, Or.inl rfl⟩
  distinct i j h := ⟨fun e => h (P.injective e), P.opposite i j⟩
  free i h := P.opposite i i ((A.isInvolution_iff_neg _).mp h).2.symm
  cover r := (P.support _).mp ⟨r, rfl⟩

private structure Axis (A : FinAbelianGroup) where
  g : Vertex A
  loop : multiple A g A.order = A.zero
  rep : Vertex A → Fin A.order
  right : ∀ x, multiple A g (rep x).val = x
  inj : Function.Injective (fun j : Fin A.order => multiple A g j.val)

private theorem axisExists (hc : ZeroInv.CyclicGroup A) : Nonempty (Axis A) := by
  obtain ⟨g, hg⟩ := hc
  obtain ⟨m, ⟨hm, hz⟩, least⟩ := periodExists A g
  have inj : Function.Injective (fun j : Fin m => multiple A g j.val) := multipleInjective least
  have onto (x : Vertex A) : ∃ j : Fin m, multiple A g j.val = x := by
    obtain ⟨j, e⟩ := (directionRepresentatives hm hz x).mp (member.mp (hg x))
    exact ⟨j, e.symm⟩
  have eq := tbFinSize (fun j : Fin m => multiple A g j.val)
    ⟨fun _ _ e => inj e, onto⟩
  subst m
  exact ⟨⟨g, hz, fun x => Classical.choose (onto x),
    fun x => Classical.choose_spec (onto x), inj⟩⟩

private theorem Axis.readMul (X : Axis A) (k : Nat) :
    (X.rep (multiple A X.g k)).val = k % A.order := by
  let j : Fin A.order := ⟨k % A.order, Nat.mod_lt _ A.order_pos⟩
  have e : X.rep (multiple A X.g k) = j :=
    X.inj ((X.right _).trans (reduceMultiple X.loop k).symm)
  exact congrArg Fin.val e

private theorem Axis.readAdd (X : Axis A) (x y : Vertex A) :
    (X.rep (A.add x y)).val = ((X.rep x).val + (X.rep y).val) % A.order := by
  have e : A.add x y = multiple A X.g ((X.rep x).val + (X.rep y).val) := by
    rw [multipleAdd, X.right, X.right]
  exact (congrArg (fun z => (X.rep z).val) e).trans (X.readMul _)

private noncomputable def Axis.chart (X : Axis A) (s : Vertex A) : CosetChart A s X.g :=
  Classical.choice (cosetChartExists A s X.g (fun x =>
    ⟨A.zero, multiple A X.g (X.rep x).val, directionZero A s,
      directionMultiple (directionSelf A X.g) _, by rw [A.zero_add, X.right]⟩))

private theorem Axis.inChart (X : Axis A) (s : Vertex A) (k : Nat) :
    InDirection A s (multiple A X.g k) ↔ (X.chart s).size ∣ k := by
  let C := X.chart s
  rw [← cosetZero, ← C.same]
  constructor
  · intro e
    have h := congrArg Fin.val e
    rw [C.atZero, C.scalar] at h
    exact Nat.dvd_of_mod_eq_zero h.symm
  · intro h
    exact Fin.ext (by rw [C.atZero, C.scalar, Nat.mod_eq_zero_of_dvd h])

private abbrev Axis.idx (X : Axis A) (s : Vertex A) := Nat.gcd A.order (X.rep s).val

private theorem Axis.size_eq (X : Axis A) (s : Vertex A) : (X.chart s).size = X.idx s := by
  let C := X.chart s
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · apply (X.inChart s _).mp
      rw [X.loop]
      exact directionZero A s
    · apply (X.inChart s _).mp
      rw [X.right]
      exact directionSelf A s
  · have inside := (X.inChart s C.size).mpr (Nat.dvd_refl _)
    obtain ⟨m, ⟨hm, hz⟩, _⟩ := periodExists A s
    obtain ⟨j, hj⟩ := (directionRepresentatives hm hz _).mp inside
    have e : multiple A X.g C.size = multiple A X.g ((X.rep s).val * j.val) :=
      hj.trans (by rw [← multipleMul, X.right])
    have t := congrArg (fun z => (X.rep z).val % X.idx s) e
    change (X.rep (multiple A X.g C.size)).val % X.idx s =
      (X.rep (multiple A X.g ((X.rep s).val * j.val))).val % X.idx s at t
    have reduce (v : Nat) : v % A.order % X.idx s = v % X.idx s :=
      Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left A.order (X.rep s).val)
    simp only [X.readMul, reduce] at t
    exact Nat.dvd_of_mod_eq_zero (t.trans (Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right A.order (X.rep s).val) j.val)))

private theorem Axis.spec (X : Axis A) (s : Vertex A) : DirectionIndex A s (X.idx s) :=
  X.size_eq s ▸ (X.chart s).index

private theorem Axis.mem (X : Axis A) (s x : Vertex A) :
    InDirection A s x ↔ X.idx s ∣ (X.rep x).val := by
  have h := X.inChart s (X.rep x).val
  rwa [X.right, X.size_eq] at h

private theorem Axis.same (X : Axis A) (s x y : Vertex A) :
    InSameCoset A s x y ↔ (X.rep x).val % X.idx s = (X.rep y).val % X.idx s := by
  let C := X.chart s
  have val (z : Vertex A) : (C.label z).val = (X.rep z).val % X.idx s := calc
    _ = (C.label (multiple A X.g (X.rep z).val)).val := by rw [X.right]
    _ = (X.rep z).val % C.size := C.scalar _
    _ = _ := by rw [show C.size = X.idx s from X.size_eq s]
  rw [← C.same, ← val x, ← val y]
  exact ⟨fun e => congrArg Fin.val e, fun e => Fin.ext e⟩

private theorem Axis.double (X : Axis A) {s t : Vertex A}
    (h : InDirection A s (A.add t t)) : X.idx s ∣ 2 * X.idx t := by
  apply (divideDoubledIndex (d := X.idx s) (u := (X.rep t).val)
    (Nat.gcd_dvd_left A.order (X.rep s).val)).mp
  rw [← X.size_eq s]
  apply (X.inChart s _).mp
  rw [Nat.two_mul, multipleAdd, X.right]
  exact h

private theorem quotientIndex (s : Vertex A) :
    DirectionIndex A s (ZeroInv.quotient A s).B.order := by
  let Q := ZeroInv.quotient A s
  refine ⟨Q.proj, Q.onto, fun x y => (Q.same x y).trans ?_⟩
  exact ⟨fun ⟨z, h, e⟩ => ⟨z, member.mp h, e⟩,
    fun ⟨z, h, e⟩ => ⟨z, member.mpr h, e⟩⟩

private def pick {T : Type} (a b c : T) (d : Fin 3) : T :=
  if d = 0 then a else if d = 1 then b else c

private abbrev width := pick 3 4 (6 : Nat)
private abbrev jump := pick 9 4 (6 : Fin 12)
private def res (d : Fin 3) (x : Fin 12) := x.val % width d

private structure Layout (D : Directions A S) where
  pos : Vertex A → Fin 12
  plus : ∀ x y, pos (A.add x y) = pos x + pos y
  zero : pos A.zero = 0
  unit : Vertex A
  atUnit : pos unit = 1
  moves : ∀ d, pos (D.dir d) = jump d
  same : ∀ d x y, InSameCoset A (D.dir d) x y ↔ res d (pos x) = res d (pos y)
  base : Fin 3 → Vertex A
  basePos : ∀ l, pos (base l) = 0
  baseInj : Function.Injective base

private theorem residues : ∀ (d : Fin 3) (z : Fin 12),
    Nat.gcd 12 z.val = width d → z = jump d ∨ -z = jump d := by decide

private theorem layoutExists (X : Axis A) (D : Directions A S)
    (idx : ∀ d, X.idx (D.dir d) = width d) (div12 : 12 ∣ A.order) (big : 24 < A.order) :
    ∃ E : Directions A S, Nonempty (Layout E) := by
  let raw (x : Vertex A) := Fin.ofNat 12 (X.rep x).val
  have rm (k : Nat) : raw (multiple A X.g k) = Fin.ofNat 12 k := by
    apply Fin.ext
    change (X.rep (multiple A X.g k)).val % 12 = k % 12
    rw [X.readMul, Nat.mod_mod_of_dvd _ div12]
  have ra (x y : Vertex A) : raw (A.add x y) = raw x + raw y := by
    apply Fin.ext
    change (X.rep (A.add x y)).val % 12 =
      ((X.rep x).val % 12 + (X.rep y).val % 12) % 12
    rw [X.readAdd, Nat.mod_mod_of_dvd _ div12, ← Nat.add_mod]
  have gc (d : Fin 3) : Nat.gcd 12 (raw (D.dir d)).val = width d := calc
    Nat.gcd 12 ((X.rep (D.dir d)).val % 12) = Nat.gcd 12 (X.rep (D.dir d)).val :=
      (Nat.gcd_comm ..).trans (Nat.gcd_rec 12 _).symm
    _ = Nat.gcd (Nat.gcd 12 A.order) (X.rep (D.dir d)).val := by rw [Nat.gcd_eq_left div12]
    _ = Nat.gcd 12 (X.idx (D.dir d)) := Nat.gcd_assoc ..
    _ = width d := by rw [idx]; rcases finThree d with rfl | rfl | rfl <;> decide
  have rz : raw A.zero = 0 := rm 0
  have rn (x : Vertex A) : raw (A.neg x) = -raw x := by
    have e := ra (A.neg x) x
    rw [A.add_left_neg, rz] at e
    exact (by decide : ∀ p q : Fin 12, 0 = p + q → p = -q) _ _ e
  let sign (d : Fin 3) := decide (raw (D.dir d) ≠ jump d)
  let E := directions ((triple D).resign sign)
  let base (l : Fin 3) := multiple A X.g (12 * l.val)
  refine ⟨E, ⟨{ pos := raw, plus := ra, zero := rz, unit := multiple A X.g 1,
                 atUnit := rm 1, moves := ?_, same := ?_, base := base,
                 basePos := ?_, baseInj := ?_ }⟩⟩
  · intro d
    change raw (signed (A := A) (sign d) (D.dir d)) = jump d
    by_cases h : raw (D.dir d) = jump d
    · have e : sign d = false := by simp [sign, h]
      exact (congrArg (fun b => raw (signed (A := A) b (D.dir d))) e).trans h
    · have e : sign d = true := decide_eq_true h
      have opposite := (residues d _ (gc d)).resolve_left h
      exact (congrArg (fun b => raw (signed (A := A) b (D.dir d))) e).trans
        ((rn _).trans opposite)
  · intro d x y
    change InSameCoset A (signed (A := A) (sign d) (D.dir d)) x y ↔
      res d (raw x) = res d (raw y)
    rw [sameSigned, X.same, idx]
    have dv := (by decide : ∀ k : Fin 3, width k ∣ 12) d
    have reduce (v : Nat) : v % 12 % width d = v % width d := Nat.mod_mod_of_dvd _ dv
    simp only [res, raw, Fin.val_ofNat, reduce]
  · intro l
    exact (rm (12 * l.val)).trans (Fin.ext (Nat.mul_mod_right ..))
  · intro x y e
    have eq := congrArg (fun z => (X.rep z).val) e
    change (X.rep (multiple A X.g (12 * x.val))).val =
      (X.rep (multiple A X.g (12 * y.val))).val at eq
    have hx := x.isLt
    have hy := y.isLt
    rw [X.readMul, X.readMul, Nat.mod_eq_of_lt (show 12*x.val < A.order by omega),
      Nat.mod_eq_of_lt (show 12*y.val < A.order by omega)] at eq
    exact Fin.ext (by omega)

private abbrev Port := Fin 7 × Bool

private def red (s : Fin 7) : Fin 3 := if s.val < 2 then 0 else if s.val < 4 then 1 else 0
private def blue (s : Fin 7) : Fin 3 := if s.val < 2 then 1 else 2
private def level (s : Fin 7) : Fin 3 := if s.val < 2 then 0 else if s.val < 4 then 1 else 2
private def shift (s : Fin 7) : Fin 3 :=
  Fin.ofNat 3 (if s.val < 2 then s.val else if s.val < 4 then s.val - 2 else s.val - 4)

private abbrev Active (s : Fin 7) (d : Fin 3) := d = red s ∨ d = blue s
private def other (s : Fin 7) (d : Fin 3) := if d = red s then blue s else red s
private def extra (d : Fin 3) (p : Port) := if p.2 then some (other p.1 d) else none
private def address (d : Fin 3) (p : Port) : Fin 12 :=
  Fin.ofNat 12 (shift p.1).val + (extra d p).elim 0 jump

private def ports (d : Fin 3) : List Port :=
  let ids : List (Fin 7) := pick [0,1,4,5,6] [0,1,2,3] [2,3,4,5,6] d
  ids.flatMap fun s => [(s,false), (s,true)]

private theorem portMem : ∀ d s b, (s,b) ∈ ports d ↔ Active s d := by decide
private theorem portND : ∀ d, (ports d).Nodup := by decide
private theorem rb : ∀ s, red s ≠ blue s := by decide

private theorem addressTable : ∀ d s t b c, Active s d → Active t d →
    address d (s,b) = address d (t,c) →
    shift s = shift t ∧ extra d (s,b) = extra d (t,c) ∧
      (level s = level t → (s,b) = (t,c)) := by decide

private abbrev step (D : Directions A S) (d : Fin 3) (x : Vertex A) := A.add x (D.dir d)

private def offset {D : Directions A S} (M : Layout D) : Fin 3 → Vertex A :=
  pick A.zero M.unit (A.add M.unit M.unit)

private theorem offsetPos {D : Directions A S} (M : Layout D) (k : Fin 3) :
    M.pos (offset M k) = Fin.ofNat 12 k.val := by
  rcases finThree k with rfl | rfl | rfl
  · exact M.zero
  · exact M.atUnit
  · change M.pos (A.add M.unit M.unit) = 2
    rw [M.plus, M.atUnit] <;> rfl

private def origin (D : Directions A S) (M : Layout D) (s : Fin 7) :=
  A.add (M.base (level s)) (offset M (shift s))

private def tail (D : Directions A S) (M : Layout D) (d : Fin 3) (p : Port) :=
  if p.2 then step D (other p.1 d) (origin D M p.1) else origin D M p.1

private theorem tailForm (D : Directions A S) (M : Layout D) (d : Fin 3) (p : Port) :
    tail D M d p = A.add (M.base (level p.1))
      (A.add (offset M (shift p.1)) ((extra d p).elim A.zero D.dir)) := by
  obtain ⟨s,b⟩ := p
  cases b with
  | false =>
    change A.add (M.base (level s)) (offset M (shift s)) =
      A.add (M.base (level s)) (A.add (offset M (shift s)) A.zero)
    rw [A.add_zero]
  | true => exact A.add_assoc _ _ _

private theorem tailPos (D : Directions A S) (M : Layout D) (d : Fin 3) (p : Port) :
    M.pos (tail D M d p) = address d p := by
  have opt (e : Option (Fin 3)) : M.pos (e.elim A.zero D.dir) = e.elim 0 jump := by
    cases e with
    | none => exact M.zero
    | some j => exact M.moves j
  rw [tailForm, M.plus, M.basePos, M.plus, offsetPos, opt] <;>
    exact (by decide : ∀ z : Fin 12, 0 + z = z) _

private theorem tailUnique (D : Directions A S) (M : Layout D) {d : Fin 3} {p q : Port}
    (hp : Active p.1 d) (hq : Active q.1 d) (eq : tail D M d p = tail D M d q) : p = q := by
  have ev := congrArg M.pos eq
  rw [tailPos, tailPos] at ev
  obtain ⟨hs, he, doneH⟩ := addressTable d p.1 q.1 p.2 q.2 hp hq ev
  apply doneH
  apply M.baseInj
  rw [tailForm, tailForm, hs, he] at eq
  exact A.add_right_cancel eq

private abbrev Face {n : Nat} {adj : Fin n → Fin n → Prop} (F : Factors adj) :=
  ZeroInv.Closure.Square F

private def face (D : Directions A S) (M : Layout D) (s : Fin 7) : Face (initial D) :=
  directionSquare D (red s) (blue s) (rb s) (origin D M s)

private theorem rim (D : Directions A S) (r b : Fin 3) (ne : r ≠ b) (o : Vertex A)
    (d : Fin 3) (x : Vertex A) :
    (directionSquare D r b ne o).border x (step D d x) ↔
      (d = r ∧ (x = o ∨ x = step D b o)) ∨ (d = b ∧ (x = o ∨ x = step D r o)) := by
  have uniq (j : Fin 3) (t : Vertex A) :
      SameUndirEdge x (step D d x) t (step D j t) → d = j ∧ x = t :=
    (triple D).positiveEdgeUnique
  have h₁ := uniq r o
  have h₂ := uniq r (step D b o)
  have h₃ := uniq b o
  have h₄ := uniq b (step D r o)
  have hh := rectangle A o (D.dir r) (D.dir b)
  simp only [SameUndirEdge, step] at h₁ h₂ h₃ h₄
  change (((x = o ∨ x = step D b (step D r o)) ∧
    (step D d x = step D r o ∨ step D d x = step D b o)) ∨
    ((step D d x = o ∨ step D d x = step D b (step D r o)) ∧
    (x = step D r o ∨ x = step D b o))) ↔ _
  unfold step
  grind (splits := 32) only

private theorem faceHit (D : Directions A S) (M : Layout D) (s : Fin 7)
    (d : Fin 3) (x : Vertex A) :
    (face D M s).border x (step D d x) ↔
      Active s d ∧ ∃ b : Bool, x = tail D M d (s,b) := by
  unfold face
  rw [rim, Bool.exists_bool]
  by_cases hr : d = red s
  · subst d
    simp [Active, tail, other, rb s]
  · by_cases hb : d = blue s
    · subst d
      simp [Active, tail, other, (rb s).symm]
    · simp [Active, hr, hb]

private theorem borderAdj {n : Nat} {adj : Fin n → Fin n → Prop} {F : Factors adj}
    (q : Face F) {x y : Fin n} (h : q.border x y) : adj x y := by
  rcases h with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
  all_goals first
    | exact F.allowed q.ab
    | exact F.allowed q.bc
    | exact F.allowed q.cd
    | exact F.allowed q.da
    | exact F.allowed ((F.regular _).symm q.ab)
    | exact F.allowed ((F.regular _).symm q.bc)
    | exact F.allowed ((F.regular _).symm q.cd)
    | exact F.allowed ((F.regular _).symm q.da)

private abbrev Apart {n : Nat} {adj : Fin n → Fin n → Prop} {F : Factors adj}
    (q r : Face F) := ∀ ⦃x y⦄, q.border x y → ¬ r.border x y

private theorem apart (D : Directions A S) (M : Layout D) (s t : Fin 7) (ne : s ≠ t) :
    Apart (face D M s) (face D M t) := by
  intro x y hs ht
  obtain ⟨d, z, h⟩ := ((triple D).adjIffEdge x y).mp (borderAdj _ hs)
  change SameUndirEdge x y z (step D d z) at h
  have atEdge (j : Fin 7) (hit : (face D M j).border x y) :
      (face D M j).border z (step D d z) := by
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · simpa only [hx, hy] using hit
    · have rev : (face D M j).border y x := Or.symm hit
      simpa only [hy, hx] using rev
  obtain ⟨sa, b, eb⟩ := (faceHit D M s d z).mp (atEdge s hs)
  obtain ⟨ta, c, ec⟩ := (faceHit D M t d z).mp (atEdge t ht)
  have eq : (s,b) = (t,c) := tailUnique D M sa ta (eb.symm.trans ec)
  exact ne (congrArg Prod.fst eq)

private theorem crossEdges {n : Nat} {adj : Fin n → Fin n → Prop} {F G : Factors adj}
    (q : Face F)
    (take : ∀ {x y}, q.border x y → ∀ k, q.flip.edge k x y → G.edge k x y) :
    (G.edge q.red q.a q.d ∧ G.edge q.red q.b q.c) ∧
    (G.edge q.blue q.a q.b ∧ G.edge q.blue q.d q.c) := by
  have blueOn {x y} (hit : q.border x y) (e : F.edge q.red x y) : G.edge q.blue x y := by
    apply take hit
    apply (q.onBorder hit).mpr
    change F.edge (if q.blue = q.red then q.blue else if q.blue = q.blue then q.red else q.blue) x y
    rwa [ite_eq_right q.different.symm, ite_eq_left rfl]
  have ad : q.border q.a q.d := Or.inl ⟨Or.inl rfl, Or.inr rfl⟩
  have bc : q.border q.b q.c := Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
  have ab : q.border q.a q.b := Or.inl ⟨Or.inl rfl, Or.inl rfl⟩
  have dc : q.border q.d q.c := Or.inr ⟨Or.inr rfl, Or.inr rfl⟩
  exact ⟨⟨take ad _ (q.transfer ad ((F.regular _).symm q.da)),
    take bc _ (q.transfer bc q.bc)⟩,
    ⟨blueOn ab q.ab, blueOn dc ((F.regular _).symm q.cd)⟩⟩

private theorem flipBatch {n : Nat} {adj : Fin n → Fin n → Prop} {F : Factors adj}
    (qs : List (Face F)) (sep : qs.Pairwise Apart) :
    ∃ G : Factors adj,
      (∀ x y, (∀ q ∈ qs, ¬ q.border x y) → ∀ k, (G.edge k x y ↔ F.edge k x y)) ∧
      ∀ q ∈ qs, ∀ {x y}, q.border x y → ∀ k, (G.edge k x y ↔ q.flip.edge k x y) := by
  induction qs with
  | nil => exact ⟨F, fun _ _ _ _ => Iff.rfl, fun _ h => nomatch h⟩
  | cons q qs ih =>
    obtain ⟨apartQ, rest⟩ := List.pairwise_cons.mp sep
    obtain ⟨T, off, hit⟩ := ih rest
    have keep {x y} (b : q.border x y) (k : Fin 3) : T.edge k x y ↔ F.edge k x y :=
      off x y (fun w hw => apartQ w hw b) k
    let r : Face T := {
      red := q.red, blue := q.blue, different := q.different
      a := q.a, b := q.b, c := q.c, d := q.d
      ab := (keep (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩ : q.border q.a q.b) _).mpr q.ab
      bc := (keep (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩ : q.border q.b q.c) _).mpr q.bc
      cd := (keep (Or.inl ⟨Or.inr rfl, Or.inr rfl⟩ : q.border q.c q.d) _).mpr q.cd
      da := (keep (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩ : q.border q.d q.a) _).mpr q.da }
    refine ⟨r.flip, ?_, ?_⟩
    · intro x y miss k
      exact (r.offBorder (k := k) (miss q List.mem_cons_self)).trans
        (off x y (fun w hw => miss w (List.mem_cons_of_mem _ hw)) k)
    · intro w hw x y b k
      rcases List.mem_cons.mp hw with e | e
      · subst w
        exact (r.onBorder (k := k) b).trans ((keep b _).trans (q.onBorder (k := k) b).symm)
      · exact (r.offBorder (k := k) (fun h => apartQ w e h b)).trans (hit w e b k)

private theorem switched (D : Directions A S) (M : Layout D) :
    ∃ G : Factors (CayleyAdj A S.gens),
      (∀ d x, (∀ p ∈ ports d, x ≠ tail D M d p) → G.edge d x (step D d x)) ∧
      ∀ d s, Active s d →
        G.edge d (tail D M d (s,false)) (tail D M d (s,true)) ∧
        G.edge d (step D d (tail D M d (s,false))) (step D d (tail D M d (s,true))) := by
  let qs := (List.finRange 7).map (face D M)
  have sep : qs.Pairwise Apart :=
    List.pairwise_map.mpr ((List.nodup_finRange 7).imp (fun {s t} ne => apart D M s t ne))
  obtain ⟨G, missed, hitOn⟩ := flipBatch qs sep
  have memQ (s : Fin 7) : face D M s ∈ qs := List.mem_map.mpr ⟨s, List.mem_finRange _, rfl⟩
  refine ⟨G, ?_, ?_⟩
  · intro d x free
    have away : ∀ q ∈ qs, ¬ q.border x (step D d x) := by
      intro q hq hit
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hq
      obtain ⟨act, b, eq⟩ := (faceHit D M s d x).mp hit
      exact free (s,b) ((portMem d s b).mpr act) eq
    exact (missed x _ away d).mpr (Or.inl rfl)
  · intro d s h
    have edges := crossEdges (G := G) (face D M s)
      (fun hit k e => (hitOn _ (memQ s) hit k).mpr e)
    let o := origin D M s
    change G.edge d o (step D (other s d) o) ∧
      G.edge d (step D d o) (step D d (step D (other s d) o))
    rcases h with rfl | rfl
    · rw [show other s (red s) = blue s by simp [other]]
      rw [show step D (red s) (step D (blue s) o) = step D (blue s) (step D (red s) o)
        from rectangle A ..]
      exact edges.1
    · rw [show other s (blue s) = red s by simp [other, (rb s).symm]]
      exact edges.2

private def isum {T : Type} : List T → (T → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + isum xs f

private theorem isumMap {T U : Type} (xs : List T) (g : T → U) (f : U → Int) :
    isum (xs.map g) f = isum xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, isum, ih]

private theorem isumPerm {T : Type} {xs ys : List T} (h : xs.Perm ys) (f : T → Int) :
    isum xs f = isum ys f := by
  induction h <;> simp_all only [isum] <;> omega

private theorem isumCong {T : Type} (xs : List T) (f g : T → Int)
    (h : ∀ x ∈ xs, f x = g x) : isum xs f = isum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + isum xs f = g x + isum xs g
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem isumSub {T : Type} (xs : List T) (f g : T → Int) :
    isum xs (fun x => f x - g x) = isum xs f - isum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [isum, ih]; omega

private theorem sparse {n : Nat} (ys : List (Fin n)) (nd : ys.Nodup) (f : Fin n → Int)
    (off : ∀ x, x ∉ ys → f x = 0) : isum (List.finRange n) f = isum ys f := by
  let keep (x : Fin n) := decide (x ∈ ys)
  have filt (l : List (Fin n)) : isum l f = isum (l.filter keep) f := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x ∈ ys
      · have k : keep x = true := decide_eq_true h
        simp only [List.filter_cons_of_pos k, isum, ih]
      · have k : ¬ keep x = true := fun e => h (of_decide_eq_true e)
        simp only [List.filter_cons_of_neg k, isum, off x h, Int.zero_add, ih]
  have p : ((List.finRange n).filter keep).Perm ys := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter keep (List.nodup_finRange n)) nd).mpr
    intro x
    simp [keep, List.mem_finRange]
  exact (filt _).trans (isumPerm p f)

private theorem conserved {n : Nat} (next : Fin n → Fin n) (bj : IsBijective next)
    (f : Fin n → Int) (l : Fin n → Nat) (stay : ∀ x, l (next x) = l x) (r : Nat) :
    isum (List.finRange n) (fun x => if l x = r then f (next x) - f x else 0) = 0 := by
  let u (x : Fin n) := if l x = r then f x else 0
  have perm : ((List.finRange n).map next).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup
      (List.Pairwise.map next (fun x y h e => h (bj.1 x y e)) (List.nodup_finRange n))
      (List.nodup_finRange n)).mpr
    intro x
    obtain ⟨y, hy⟩ := bj.2 x
    exact ⟨fun _ => List.mem_finRange _, fun _ => List.mem_map.mpr ⟨y, List.mem_finRange _, hy⟩⟩
  have eq := (isumMap (List.finRange n) next u).symm.trans (isumPerm perm u)
  have pt : (fun x => if l x = r then f (next x) - f x else 0) =
      fun x => u (next x) - u x := by
    funext x
    by_cases h : l x = r <;> simp [u, stay, h]
  rw [pt, isumSub, eq, Int.sub_self]

private def tally {T : Type} (lab : T → Nat) (r : Nat) (f : T → Int) : List T → Int
  | [] => 0
  | p :: ps => if lab p = r then f p + tally lab r f ps else tally lab r f ps

private theorem tallySum {T : Type} (lab : T → Nat) (r : Nat) (f : T → Int) (xs : List T) :
    tally lab r f xs = isum xs (fun p => if lab p = r then f p else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : lab x = r <;> simp [tally, isum, h, ih]

private def balance (d : Fin 3) (r : Nat) (v : Fin 7 → Int) :=
  tally (fun p => res d (address d p)) r (fun p => v p.1) (ports d)

-- Each switched pair has the same signed change at both positive tails.
-- The sum on each original direction cycle is zero.
private theorem zeroChanges (d : Fin 3) (v : Fin 7 → Int)
    (bound : ∀ s, -1 ≤ v s ∧ v s ≤ 1) (eq : ∀ r, balance d r v = 0)
    (s : Fin 7) (act : Active s d) : v s = 0 := by
  rcases finThree d with rfl | rfl | rfl
  · have h0 : v 0 + (v 4 + (v 4 + 0)) = 0 := eq 0
    have h1 : v 0 + (v 1 + (v 5 + (v 5 + 0))) = 0 := eq 1
    have h2 : v 1 + (v 6 + (v 6 + 0)) = 0 := eq 2
    have b0 := bound 0
    have b1 := bound 1
    have e4 : v 4 = 0 := by omega
    have e6 : v 6 = 0 := by omega
    rcases (by decide : ∀ t : Fin 7, Active t 0 →
      t = 0 ∨ t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 6) s act with rfl | rfl | rfl | rfl | rfl <;> omega
  · have h0 : v 0 + (v 2 + 0) = 0 := eq 0
    have h1 : v 0 + (v 1 + (v 3 + 0)) = 0 := eq 1
    have h2 : v 1 + (v 2 + 0) = 0 := eq 2
    have h3 : v 3 + 0 = 0 := eq 3
    rcases (by decide : ∀ t : Fin 7, Active t 1 →
      t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) s act with rfl | rfl | rfl | rfl <;> omega
  · have h0 : v 2 + (v 4 + 0) = 0 := eq 0
    have h1 : v 3 + (v 5 + 0) = 0 := eq 1
    have h2 : v 6 + 0 = 0 := eq 2
    have h3 : v 4 + 0 = 0 := eq 3
    have h4 : v 2 + (v 5 + 0) = 0 := eq 4
    have h5 : v 3 + (v 6 + 0) = 0 := eq 5
    rcases (by decide : ∀ t : Fin 7, Active t 2 →
      t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6) s act with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem links (d : Fin 3) (C : Nat → Int)
    (h : ∀ s, Active s d →
      C (res d (address d (s,false))) = C (res d (address d (s,true)))) (p : Fin 12) :
    C (res d p) = C 0 := by
  rcases finThree d with rfl | rfl | rfl
  · have a : C 0 = C 1 := h 0 (by decide)
    have b : C 1 = C 2 := h 1 (by decide)
    rcases (by decide : ∀ z : Fin 12, res 0 z = 0 ∨ res 0 z = 1 ∨ res 0 z = 2) p
      with e | e | e <;> rw [e] <;> grind only
  · have a : C 0 = C 1 := h 0 (by decide)
    have b : C 1 = C 2 := h 1 (by decide)
    have c : C 1 = C 3 := h 3 (by decide)
    rcases (by decide : ∀ z : Fin 12,
      res 1 z = 0 ∨ res 1 z = 1 ∨ res 1 z = 2 ∨ res 1 z = 3) p
      with e | e | e | e <;> rw [e] <;> grind only
  · have a : C 0 = C 4 := h 2 (by decide)
    have b : C 1 = C 5 := h 3 (by decide)
    have c : C 0 = C 3 := h 4 (by decide)
    have e : C 1 = C 4 := h 5 (by decide)
    have f : C 2 = C 5 := h 6 (by decide)
    rcases (by decide : ∀ z : Fin 12,
      res 2 z = 0 ∨ res 2 z = 1 ∨ res 2 z = 2 ∨ res 2 z = 3 ∨
        res 2 z = 4 ∨ res 2 z = 5) p with k | k | k | k | k | k <;> rw [k] <;> grind only

private theorem largeCase (D : Directions A S) (M : Layout D) : HasThreeHamiltonDecomp A S := by
  classical
  obtain ⟨G, off, across⟩ := switched D M
  apply G.toDecomp A.order_pos
  intro d x y
  let f (z : Vertex A) : Int := if Walk (G.edge d) x z then 1 else 0
  let l (z : Vertex A) := res d (M.pos z)
  let delta (z : Vertex A) := f (step D d z) - f z
  let v (s : Fin 7) := delta (tail D M d (s,false))
  have along {u w} (e : G.edge d u w) : f u = f w := by
    have iffW : Walk (G.edge d) x u ↔ Walk (G.edge d) x w :=
      ⟨fun a => .join a (.edge e), fun a => .join a (.back (.edge e))⟩
    simp only [f, iffW]
  have rangeF (z : Vertex A) : 0 ≤ f z ∧ f z ≤ 1 := by
    by_cases h : Walk (G.edge d) x z <;> simp [f, h] <;> decide
  have bound (s : Fin 7) : -1 ≤ v s ∧ v s ≤ 1 := by
    have h := rangeF (tail D M d (s,false))
    have k := rangeF (step D d (tail D M d (s,false)))
    dsimp only [v, delta]
    omega
  have act (p : Port) (hp : p ∈ ports d) : Active p.1 d := (portMem d p.1 p.2).mp hp
  have paired (p : Port) (hp : p ∈ ports d) : delta (tail D M d p) = v p.1 := by
    obtain ⟨s,b⟩ := p
    cases b with
    | false => rfl
    | true =>
      have h := across d s (act (s,true) hp)
      dsimp only [v, delta]
      rw [along h.1, along h.2]
  let used := (ports d).map (tail D M d)
  have nd : used.Nodup := List.pairwise_map.mpr
    ((portND d).imp_of_mem (fun {p q} hp hq ne eq =>
      ne (tailUnique D M (act p hp) (act q hq) eq)))
  have uncut (z : Vertex A) (hz : z ∉ used) : delta z = 0 := by
    have e := off d z (fun p hp h => hz (List.mem_map.mpr ⟨p, hp, h.symm⟩))
    exact Int.sub_eq_zero.mpr (along e).symm
  have stay (z : Vertex A) : l (step D d z) = l z :=
    ((M.same d z _).mp ⟨_, directionSelf A _, rfl⟩).symm
  have equations (r : Nat) : balance d r v = 0 := by
    let wt (z : Vertex A) := if l z = r then delta z else 0
    have bj : IsBijective (step D d) := ⟨fun _ _ e => A.add_right_cancel e,
      fun z => ⟨A.add z (A.neg (D.dir d)), by
        change A.add (A.add z (A.neg (D.dir d))) (D.dir d) = z
        rw [A.add_assoc, A.add_left_neg, A.add_zero]⟩⟩
    calc
      _ = isum (ports d) (fun p => if res d (address d p) = r then v p.1 else 0) :=
        tallySum (fun p : Port => res d (address d p)) r (fun p => v p.1) (ports d)
      _ = isum (ports d) (fun p => wt (tail D M d p)) := by
        apply isumCong
        intro p hp
        simp only [wt, l, tailPos, paired p hp]
      _ = isum used wt := (isumMap (ports d) (tail D M d) wt).symm
      _ = isum (List.finRange A.order) wt := (sparse used nd wt (fun z hz => by
        simp [wt, uncut z hz])).symm
      _ = 0 := conserved (step D d) bj f l stay r
  have dz (z : Vertex A) : delta z = 0 := by
    by_cases hz : z ∈ used
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
      exact (paired p hp).trans (zeroChanges d v bound equations p.1 (act p hp))
    · exact uncut z hz
  have onClass (u w : Vertex A) (eq : l u = l w) : f u = f w := by
    obtain ⟨z, hz, ez⟩ := (M.same d u w).mpr eq
    obtain ⟨m, ⟨hm, ret⟩, _⟩ := periodExists A (D.dir d)
    obtain ⟨j, ej⟩ := (directionRepresentatives hm ret z).mp hz
    have fixed (k : Nat) : f (A.add u (multiple A (D.dir d) k)) = f u := by
      induction k with
      | zero => rw [multiple, A.add_zero]
      | succ k ih =>
        change f (A.add u (A.add (multiple A (D.dir d) k) (D.dir d))) = f u
        rw [← A.add_assoc]
        exact (Int.sub_eq_zero.mp (dz (A.add u (multiple A (D.dir d) k)))).trans ih
    rw [← ez, ej]
    exact (fixed j.val).symm
  let C (r : Nat) := if h : ∃ z, l z = r then f (Classical.choose h) else 0
  have atLabel (z : Vertex A) : C (l z) = f z := by
    have h : ∃ w, l w = l z := ⟨z,rfl⟩
    simp only [C, dite_eq_left h]
    exact onClass _ _ (Classical.choose_spec h)
  have connected (z : Vertex A) : C (l z) = C 0 := by
    refine links d C ?_ (M.pos z)
    intro s hs
    have eq := (atLabel (tail D M d (s,false))).trans
      ((along (across d s hs).1).trans (atLabel (tail D M d (s,true))).symm)
    simpa only [l, tailPos] using eq
  have eq := (atLabel y).symm.trans ((connected y).trans ((connected x).symm.trans (atLabel x)))
  have fx : f x = 1 := ite_eq_left (Walk.stay x)
  by_cases h : Walk (G.edge d) x y
  · exact h
  · have fy : f y = 0 := ite_eq_right h
    omega

private theorem order24 (X : Axis A) (D : Directions A S) (hn : A.order = 24)
    (idx : ∀ d, X.idx (D.dir d) = width d) : HasThreeHamiltonDecomp A S := by
  let J (d : Fin 3) : Fin 24 := ⟨(X.rep (D.dir d)).val,
    Nat.lt_of_lt_of_le (X.rep _).isLt (Nat.le_of_eq hn)⟩
  let lift (x : Fin 24) : Fin A.order := ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_of_eq hn.symm)⟩
  let f (x : Fin 24) := multiple A X.g x.val
  have inj : Function.Injective f := by
    intro x y e
    have he : lift x = lift y := X.inj e
    have valEq := congrArg Fin.val he
    exact Fin.ext valEq
  have bj : IsBijective f := ⟨fun _ _ e => inj e, fun x =>
    ⟨⟨(X.rep x).val, Nat.lt_of_lt_of_le (X.rep x).isLt (Nat.le_of_eq hn)⟩, X.right x⟩⟩
  have gc (d : Fin 3) : Nat.gcd 24 (J d).val = width d :=
    (congrArg (fun n => Nat.gcd n (X.rep (D.dir d)).val) hn).symm.trans (idx d)
  have ret : multiple A X.g 24 = A.zero := (congrArg (multiple A X.g) hn.symm).trans X.loop
  have move (d : Fin 3) (x : Fin 24) :
      f (jump24 (J 0) (J 1) (J 2) d x) = step D d (f x) := by
    have sel : pick (J 0) (J 1) (J 2) d = J d := by
      rcases finThree d with rfl | rfl | rfl <;> rfl
    change multiple A X.g ((x.val + (pick (J 0) (J 1) (J 2) d).val) % 24) = _
    rw [sel, reduceMultiple ret, multipleAdd]
    exact congrArg (A.add (f x)) (X.right (D.dir d))
  apply gcdThreeOrder24Cayley A S (J 0) (J 1) (J 2) (gc 0) (gc 1) (gc 2) f bj
  intro x y
  constructor
  · rintro ⟨d, h | h⟩
    · exact (initial D).allowed (c := d) (Or.inl ((move d x).symm.trans (congrArg f h)))
    · exact (initial D).allowed (c := d) (Or.inr ((move d y).symm.trans (congrArg f h)))
  · intro h
    obtain ⟨d, hd⟩ := (initial D).cover h
    change step D d (f x) = f y ∨ step D d (f y) = f x at hd
    exact ⟨d, hd.elim (fun e => Or.inl (inj ((move d x).trans e)))
      (fun e => Or.inr (inj ((move d y).trans e)))⟩

private theorem exceptional (X : Axis A) (D : Directions A S)
    (idx : ∀ d, X.idx (D.dir d) = width d) : HasThreeHamiltonDecomp A S := by
  have dv (d : Fin 3) : width d ∣ A.order :=
    idx d ▸ Nat.gcd_dvd_left A.order (X.rep (D.dir d)).val
  have h3 : 3 ∣ A.order := dv 0
  have h4 : 4 ∣ A.order := dv 1
  have div12 : 12 ∣ A.order := Nat.lcm_dvd h3 h4
  by_cases n24 : A.order = 24
  · exact order24 X D n24 idx
  by_cases n12 : A.order = 12
  · let s := D.dir 2
    let t := (X.rep s).val
    have six : 6 ∣ t := (congrArg (fun n => n ∣ t) (idx 2)).mp (Nat.gcd_dvd_right A.order t)
    obtain ⟨k, hk⟩ := six
    have dbl : 12 ∣ t + t := ⟨k, by omega⟩
    have ret : multiple A X.g 12 = A.zero := (congrArg (multiple A X.g) n12.symm).trans X.loop
    have twice : A.add s s = A.zero := calc
      A.add s s = multiple A X.g (t+t) := by
        rw [multipleAdd]
        exact (congrArg (fun v => A.add v v) (X.right s)).symm
      _ = multiple A X.g ((t+t) % 12) := (reduceMultiple ret _).symm
      _ = A.zero := congrArg (multiple A X.g) (Nat.mod_eq_zero_of_dvd dbl)
    obtain ⟨r, hr⟩ := D.named 2
    exact False.elim (D.free 2 ⟨fun e => S.gens_ne_zero r (hr.trans e), twice⟩)
  have big : 24 < A.order := by
    obtain ⟨k, hk⟩ := div12
    have pos := A.order_pos
    omega
  obtain ⟨E, ⟨M⟩⟩ := layoutExists X D idx div12 big
  exact largeCase E M

private abbrev Two := ∀ (A : FinAbelianGroup) (S : SixRegCayley A), ZeroInv.CyclicGroup A →
  ∀ (D : Directions A S) (i : Fin 3), DirectionIndex A (D.dir i) 2 → HasThreeHamiltonDecomp A S

private theorem ordered (B : AlspachSixReg.ClassicalInvFreeBaselines) (two : Two)
    (X : Axis A) (hc : ZeroInv.CyclicGroup A) (D : Directions A S)
    (idx0 : X.idx (D.dir 0) = 3) (order : X.idx (D.dir 1) ≤ X.idx (D.dir 2)) :
    HasThreeHamiltonDecomp A S := by
  classical
  let d (j : Fin 3) := X.idx (D.dir j)
  have h0 : d 0 = 3 := idx0
  have spec (j : Fin 3) : DirectionIndex A (D.dir j) (d j) := X.spec _
  have free := (triple D).free
  by_cases odd : A.order % 2 = 1
  · exact B.wlk09 A S free odd
  by_cases one : ∃ j, d j = 1
  · obtain ⟨j, hj⟩ := one
    apply B.dean06 A S (D.dir j) free (D.named j)
    intro x
    apply (X.mem _ _).mpr
    change d j ∣ (X.rep x).val
    exact (congrArg (fun n => n ∣ (X.rep x).val) hj).mpr (Nat.one_dvd _)
  by_cases small : ∃ j, d j = 2
  · obtain ⟨j, hj⟩ := small
    exact two A S hc D j (hj ▸ spec j)
  have lo (j : Fin 3) : 3 ≤ d j := by
    have p : 0 < d j := Nat.gcd_pos_of_pos_left _ A.order_pos
    have h1 : d j ≠ 1 := fun e => one ⟨j,e⟩
    have h2 : d j ≠ 2 := fun e => small ⟨j,e⟩
    omega
  by_cases solved : HasThreeHamiltonDecomp A S
  · exact solved
  have stopped (j : Fin 3) (big : 4 ≤ d j) : ∃ k, k ≠ j ∧ d j ∣ 2 * d k := by
    apply Classical.byContradiction
    intro no
    apply solved
    apply B.westlund14 A S (D.dir j) (d j) free (by omega) (D.named j) (spec j) big
    intro x gen hp hn inside
    obtain ⟨k, e | e⟩ := ((triple D).support x).mp gen
    · change x = D.dir k at e
      have ne : k ≠ j := fun h => hp (e.trans (congrArg D.dir h))
      rw [e] at inside
      exact no ⟨k, ne, X.double inside⟩
    · change x = A.neg (D.dir k) at e
      have ne : k ≠ j := fun h => hn (e.trans (congrArg (fun t => A.neg (D.dir t)) h))
      have neg := directionNeg inside
      have hit : InDirection A (D.dir j) (A.add (D.dir k) (D.dir k)) := by
        simpa only [e, A.neg_add, A.neg_neg] using neg
      exact no ⟨k, ne, X.double hit⟩
  have badB (large : 4 ≤ d 1) : d 1 ∣ 6 ∨ d 1 ∣ 2 * d 2 := by
    obtain ⟨k, ne, div⟩ := stopped 1 large
    rcases finThree k with rfl | rfl | rfl
    · exact Or.inl (by simpa only [h0] using div)
    · exact False.elim (ne rfl)
    · exact Or.inr div
  have badC (large : 4 ≤ d 2) : d 2 ∣ 6 ∨ d 2 ∣ 2 * d 1 := by
    obtain ⟨k, ne, div⟩ := stopped 2 large
    rcases finThree k with rfl | rfl | rfl
    · exact Or.inl (by simpa only [h0] using div)
    · exact Or.inr div
    · exact False.elim (ne rfl)
  have connected : ¬ (3 ∣ d 1 ∧ 3 ∣ d 2) := by
    intro both
    have allDir (k : Fin 3) : InDirection A (D.dir 0) (D.dir k) := by
      apply (X.mem _ _).mpr
      have div : 3 ∣ d k := by
        rcases finThree k with rfl | rfl | rfl
        · exact (congrArg (fun n => 3 ∣ n) h0).mpr (Nat.dvd_refl 3)
        · exact both.1
        · exact both.2
      exact (congrArg (fun n => n ∣ (X.rep (D.dir k)).val) idx0).mpr
        (Nat.dvd_trans div (Nat.gcd_dvd_right A.order (X.rep (D.dir k)).val))
    have allV := generatedClosure S (InDirection A (D.dir 0)) (directionZero A _) (by
      intro x r hx
      apply directionAdd hx
      obtain ⟨k, e | e⟩ := D.cover r
      · exact e.symm ▸ allDir k
      · exact e.symm ▸ directionNeg (allDir k))
    have imp := (X.inChart (D.dir 0) 1).mp (allV _)
    rw [X.size_eq, idx0] at imp
    exact (by decide : ¬ 3 ∣ 1) imp
  rcases gcdThreeIndices (b := d 1) (c := d 2) (lo 1) order connected badB badC with
    ⟨_, good, shape⟩ | ⟨h1, h2⟩
  · have good2 : ¬ 3 ∣ d 2 := by
      rcases shape with e | e
      · exact fun h => good (e ▸ h)
      · rw [e]
        exact fun h => good ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h)
    have d3 : 3 ∣ A.order := idx0 ▸ Nat.gcd_dvd_left A.order (X.rep (D.dir 0)).val
    have outside (j : Fin 3) (hj : ¬ 3 ∣ d j) : ¬ ZeroInv.CyclicMember A (D.dir 0) (D.dir j) := by
      intro h
      have dv := (X.mem _ _).mp (member.mp h)
      rw [idx0] at dv
      exact hj (Nat.dvd_gcd d3 dv)
    apply section4_doubled_triangle B A S D 0
    refine ⟨(indexUnique (quotientIndex (D.dir 0)) (spec 0)).trans h0, ?_⟩
    intro j ne
    rcases finThree j with rfl | rfl | rfl
    · exact False.elim (ne rfl)
    · exact outside 1 good
    · exact outside 2 good2
  · apply exceptional X D
    intro j
    rcases finThree j with rfl | rfl | rfl
    · exact idx0
    · exact h1
    · exact h2

private def reorder (D : Directions A S) (p : Fin 3 → Fin 3) (bij : IsBijective p) :
    Directions A S where
  dir j := D.dir (p j)
  named j := D.named (p j)
  distinct j k ne := D.distinct _ _ (fun e => ne (bij.1 j k e))
  free j := D.free (p j)
  cover r := by
    obtain ⟨j, e⟩ := D.cover r
    obtain ⟨k, hk⟩ := bij.2 j
    exact ⟨k, hk.symm ▸ e⟩

private theorem finish (B : AlspachSixReg.ClassicalInvFreeBaselines) (two : Two)
    (hc : ZeroInv.CyclicGroup A) (D : Directions A S) (i : Fin 3)
    (hi : DirectionIndex A (D.dir i) 3) : HasThreeHamiltonDecomp A S := by
  obtain ⟨X⟩ := axisExists hc
  obtain ⟨u,v,ui,vi,uv⟩ := (by decide : ∀ t : Fin 3, ∃ j k : Fin 3,
    j ≠ t ∧ k ≠ t ∧ j ≠ k) i
  have useOrder (j k : Fin 3) (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k)
      (le : X.idx (D.dir j) ≤ X.idx (D.dir k)) : HasThreeHamiltonDecomp A S := by
    have perm : ∀ a b c : Fin 3, b ≠ a → c ≠ a → b ≠ c → IsBijective (pick a b c) := by
      unfold IsBijective
      decide
    let E := reorder D (pick i j k) (perm i j k ji ki jk)
    exact ordered B two X hc E (indexUnique (X.spec (D.dir i)) hi) le
  by_cases h : X.idx (D.dir u) ≤ X.idx (D.dir v)
  · exact useOrder u v ui vi uv h
  · exact useOrder v u vi ui uv.symm (Nat.le_of_lt (Nat.lt_of_not_ge h))

end GcdThree

-- The index-two file also supplies this qualified spelling. Keep it local here.
open AlspachSixReg renaming ClassicalInvFreeBaselines → SectionFour.ClassicalInvFreeBaselines in
theorem section4_circulant_gcd3
    (B : SectionFour.ClassicalInvFreeBaselines)
    (hgcd2 : ∀ (A : FinAbelianGroup) (S : SixRegCayley A),
      ZeroInv.CyclicGroup A →
      ∀ (D : ZeroInv.Directions A S) (i : Fin 3),
        SectionFour.DirectionIndex A (D.dir i) 2 → HasThreeHamiltonDecomp A S)
    (A : FinAbelianGroup) (S : SixRegCayley A)
    (hcyc : ZeroInv.CyclicGroup A)
    (D : ZeroInv.Directions A S) (i : Fin 3)
    (hidx3 : SectionFour.DirectionIndex A (D.dir i) 3) :
    HasThreeHamiltonDecomp A S :=
  GcdThree.finish B hgcd2 hcyc D i hidx3

end AlspachSixReg
