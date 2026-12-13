import AlspachSixReg.Section4ThreeSheet

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

/- The small-fibre theorem handles fibres of order at most sixteen.
   For larger fibres, the two squares at column h+1 start on sheets
   one and zero. Their upper edges cut sheet two. The regular square
   at h+3 connects their heads. With this placement both families
   of horizontal coset links form paths.

   The placement was checked on finite examples. Lean elaboration
   remains to be checked on Colab. -/

namespace AlspachSixReg
namespace FourSheet

open SectionFour
open ZeroInv (Directions Walk)
open ZeroInv.Closure (Factors initial directionEdge)

variable {A : FinAbelianGroup} {S : SixRegCayley A}

private abbrev Face {n : Nat} {adj : Fin n → Fin n → Prop} (F : Factors adj) :=
  ZeroInv.Closure.Square F

private theorem member {s x : Vertex A} :
    ZeroInv.CyclicMember A s x ↔ InDirection A s x := by
  constructor
  · intro hx
    induction hx with
    | zero => exact directionZero A s
    | generator => exact directionSelf A s
    | plus _ _ ih jh => exact directionAdd ih jh
    | minus _ ih => exact directionNeg ih
  · rintro ⟨p, q, rfl⟩
    have mul (n : Nat) : ZeroInv.CyclicMember A s (multiple A s n) := by
      induction n with
      | zero => exact .zero
      | succ n ih => exact .plus ih .generator
    exact .plus (mul p) (.minus (mul q))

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

private theorem orbitWalk (s x y : Vertex A) :
    Walk (directionEdge A s) x y ↔ InSameCoset A s x y := by
  rw [ZeroInv.Closure.directionWalk]
  exact ⟨fun ⟨v, h, e⟩ => ⟨v, member.mp h, e⟩,
    fun ⟨v, h, e⟩ => ⟨v, member.mpr h, e⟩⟩

private theorem translateCoset (s w x y : Vertex A) :
    InSameCoset A s (A.add w x) (A.add w y) ↔ InSameCoset A s x y := by
  constructor <;> rintro ⟨v, h, e⟩ <;> refine ⟨v, h, ?_⟩
  · exact A.add_left_cancel ((A.add_assoc w x v).symm.trans e)
  · exact (A.add_assoc w x v).trans (congrArg (A.add w) e)

private theorem liftWalk {V : Type} {E R : V → V → Prop}
    (f : ∀ {u v}, E u v → Walk R u v) {x y} (w : Walk E x y) : Walk R x y := by
  induction w with
  | stay => exact .stay _
  | edge e => exact f e
  | back _ ih => exact .back ih
  | join _ _ ih jh => exact .join ih jh

private theorem constant {V I : Type} {E : V → V → Prop} (l : V → I)
    (f : ∀ {u v}, E u v → l u = l v) {x y} (w : Walk E x y) : l x = l y := by
  induction w with
  | stay => rfl
  | edge e => exact f e
  | back _ ih => exact ih.symm
  | join _ _ ih jh => exact ih.trans jh

private theorem grow {n : Nat} {adj : Fin n → Fin n → Prop} {G : Factors adj}
    (q : Face G) (l : Fin n → Nat) (m : Nat)
    (old : ∀ x y, Walk (G.edge q.red) x y ↔ l x - m = l y - m)
    (lo : l q.a = m) (hi : l q.c = m + 1) (x y : Fin n) :
    Walk (q.flip.edge q.red) x y ↔ l x - (m + 1) = l y - (m + 1) := by
  rw [q.joinsComponents (by intro w; have := (old _ _).mp w; omega)]
  let E u v := G.edge q.red u v ∨ (u = q.a ∧ v = q.c)
  have before {u v} (e : l u - m = l v - m) : Walk E u v :=
    liftWalk (fun t => .edge (Or.inl t)) ((old u v).mpr e)
  have reach {u} (h : l u ≤ m + 1) : Walk E u q.a := by
    by_cases t : l u ≤ m
    · exact before (by omega)
    · exact .join (before (u := u) (v := q.c) (by omega))
        (.back (.edge (Or.inr ⟨rfl, rfl⟩)))
  constructor
  · intro w
    refine constant (fun u => l u - (m + 1)) (E := E) ?_ w
    rintro u v (e | ⟨rfl, rfl⟩)
    · have := (old u v).mp (.edge e)
      omega
    · omega
  · intro e
    by_cases h : l x - m = l y - m
    · exact before h
    · exact .join (reach (by omega)) (.back (reach (by omega)))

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

private theorem strip (P : Triple A S) (F : Factors (CayleyAdj A S.gens))
    {p a : Fin 3} (ne : p ≠ a) (z : Nat → Vertex A) (l : Vertex A → Nat) (n : Nat)
    (old : ∀ x y, Walk (F.edge p) x y ↔ l x = l y)
    (ends : ∀ r, r < n → l (z r) = r ∧ l (step P p (step P a (z r))) = r + 1)
    (legal : ∀ r, r < n → ∀ d x, Hit P p a (z r) d x → Own P F d d x)
    (unique : ∀ r, r < n → ∀ s, s < n → ∀ d x,
      Hit P p a (z r) d x → Hit P p a (z s) d x → r = s) :
    ∃ G : Factors (CayleyAdj A S.gens),
      (∀ x y, Walk (G.edge p) x y ↔ l x - n = l y - n) ∧
      (∀ k, k ≠ p → k ≠ a → G.edge k = F.edge k) ∧
      (∀ k d x, (∀ r, r < n → ¬ Hit P p a (z r) d x) → (Own P G k d x ↔ Own P F k d x)) ∧
      (∀ r, r < n → ∀ d x, Hit P p a (z r) d x → Own P G (if d = p then a else p) d x) := by
  induction n with
  | zero =>
    exact ⟨F, old, fun _ _ _ => rfl, fun _ _ _ _ => Iff.rfl,
      fun r h => (Nat.not_lt_zero r h).elim⟩
  | succ n ih =>
    obtain ⟨G, comp, other, keep, painted⟩ := ih
      (fun r h => ends r (by omega)) (fun r h => legal r (by omega))
      (fun r hr s hs => unique r (by omega) s (by omega))
    have now (d x) (t : Hit P p a (z n) d x) : Own P G d d x :=
      (keep d d x (fun r hr u => by
        have := unique r (by omega) n (by omega) d x u t
        omega)).mpr (legal n (by omega) d x t)
    let q := face P G ne (z n) now
    have eqv := rim P G ne (z n) now
    obtain ⟨lo, hi⟩ := ends n (by omega)
    refine ⟨q.flip, grow q l n comp lo hi, ?_, ?_, ?_⟩
    · intro k kp ka
      exact (funext fun x => funext fun y => propext (q.otherColour kp ka x y)).trans
        (other k kp ka)
    · intro k d x free
      exact (q.offBorder (fun h => free n (by omega) ((eqv d x).mp h))).trans
        (keep k d x (fun r hr => free r (by omega)))
    · intro r hr d x t
      by_cases e : r = n
      · subst r
        exact trade q (Or.elim t (fun h => Or.inl h.1) (fun h => Or.inr h.1))
          ((eqv d x).mpr t) (now d x t)
      · exact (q.offBorder (fun u => e (unique r hr n (by omega) d x t ((eqv d x).mp u)))).mpr
          (painted r (by omega) d x t)

private def turned {n : Nat} {adj : Fin n → Fin n → Prop} {G : Factors adj}
    (q : Face G) : Face G :=
  ⟨q.blue, q.red, q.different.symm, q.a, q.d, q.c, q.b, (G.regular _).symm q.da,
    (G.regular _).symm q.cd, (G.regular _).symm q.bc, (G.regular _).symm q.ab⟩

private theorem turnedEq {n : Nat} {adj : Fin n → Fin n → Prop} {G : Factors adj}
    (q : Face G) : q.flip.edge q.blue = (turned q).flip.edge q.blue := by
  funext x y
  apply propext
  have same : (turned q).border x y ↔ q.border x y := by
    simp only [turned, ZeroInv.Closure.Square.border]
    grind (splits := 32) only
  by_cases e : q.border x y
  · refine (q.onBorder (k := q.blue) e).trans
      (Iff.trans ?_ ((turned q).onBorder (k := q.blue) (same.mpr e)).symm)
    change G.edge (if q.blue = q.red then q.blue else if q.blue = q.blue then q.red else q.blue) x y ↔
      G.edge (if q.blue = q.blue then q.red else if q.blue = q.red then q.blue else q.blue) x y
    rw [ite_eq_right q.different.symm, ite_eq_left rfl, ite_eq_left rfl]
  · exact (q.offBorder e).trans ((turned q).offBorder (fun t => e (same.mp t))).symm

private theorem localFace {I : Type} (P : Triple A S) (q : Face (initial (dirs P)))
    (l : Vertex A → I) (ab : step P q.red q.a = q.b) (dc : step P q.red q.d = q.c)
    (stable : ∀ {u v}, InSameCoset A (P.dir q.red) u v → l u = l v) (diag : l q.a = l q.c)
    (cover : ∀ x, l x = l q.a →
      InSameCoset A (P.dir q.red) q.a x ∨ InSameCoset A (P.dir q.red) q.c x) :
    (∀ x y, Walk (q.flip.edge q.red) x y → l x = l y) ∧
    (∀ x y, l x = l q.a → l y = l q.a → Walk (q.flip.edge q.red) x y) := by
  let d := P.dir q.red
  have long (x : Vertex A) : step P q.red (step P q.red x) ≠ x := by
    intro e
    have zero := A.add_left_cancel ((A.add_assoc x d d).symm.trans (e.trans (A.add_zero x).symm))
    exact (dirs P).free q.red ⟨P.nonzero _, zero⟩
  have changeGraph := q.parallelArcs (step P q.red) (fun {_ _} e => A.add_right_cancel e) long
    (fun _ => Or.inl rfl) ab dc
  let R u v := directionEdge A d u v ∨ (u = q.a ∧ v = q.c)
  have reach {x} (e : l x = l q.a) : Walk R q.a x := by
    rcases cover x e with h | h
    · exact liftWalk (fun t => .edge (Or.inl t)) ((orbitWalk ..).mpr h)
    · exact .join (.edge (Or.inr ⟨rfl, rfl⟩))
        (liftWalk (fun t => .edge (Or.inl t)) ((orbitWalk ..).mpr h))
  constructor
  · intro x y w
    refine constant l (E := R) ?_ ((changeGraph x y).mp w)
    rintro u v (e | ⟨rfl, rfl⟩)
    · exact stable ((orbitWalk ..).mp (.edge e))
    · exact diag
  · exact fun x y hx hy => (changeGraph x y).mpr (.join (.back (reach hx)) (reach hy))

private theorem byLayer {V I : Type} (l : V → I) (E : I → V → V → Prop)
    (stay : ∀ t x y, Walk (E t) x y → l x = l y)
    (join : ∀ t x y, l x = t → l y = t → Walk (E t) x y) (x y : V) :
    Walk (fun u v => E (l u) u v) x y ↔ l x = l y := by
  constructor
  · intro w
    exact constant l (fun {u v} e => stay (l u) u v (.edge e)) w
  · intro e
    have lift {t u v} (w : Walk (E t) u v) :
        l u = t → Walk (fun r s => E (l r) r s) u v := by
      induction w with
      | stay => exact fun _ => .stay _
      | @edge u v h => exact fun eq => .edge (by rw [eq]; exact h)
      | back w ih => exact fun eq => .back (ih ((stay _ _ _ w).trans eq))
      | join w _ ih jh => exact fun eq => .join (ih eq) (jh ((stay _ _ _ w).symm.trans eq))
    exact lift (join (l x) x y rfl e.symm) rfl

private structure Board (P : Triple A S) where
  h : Nat
  q : Nat
  five : 5 ≤ h
  odd : h % 2 = 1
  wide : 3 * h ≤ q
  ret : multiple A (P.dir 0) q = A.zero
  least : ∀ k, (0 < k ∧ multiple A (P.dir 0) k = A.zero) → q ≤ k
  H : CosetChart A (P.dir 1) (P.dir 0)
  K : CosetChart A (P.dir 0) (P.dir 1)
  hs : H.size = h
  ks : K.size = 4
  kc : (K.label (P.dir 2)).val = 2
  sub : InDirection A (P.dir 1) (P.dir 2)
  twice : InDirection A (P.dir 2) (A.add (P.dir 1) (P.dir 1))

/- Rows u and v give two choices of origin on sheet two. -/
private inductive Row where
  | x | y | z | u | v
  deriving DecidableEq

private def tag : Row → Nat
  | .x => 0
  | .y => 1
  | .z => 3
  | .u => 2
  | .v => 2

private def base (P : Triple A S) : Row → Vertex A
  | .x => A.zero
  | .y => P.dir 1
  | .z => A.add (P.dir 1) (P.dir 2)
  | .u => A.add (P.dir 1) (P.dir 1)
  | .v => P.dir 2

private def pt (P : Triple A S) (s : Row) (t : Nat) :=
  A.add (base P s) (multiple A (P.dir 0) t)

private theorem forward (P : Triple A S) (s : Row) (t : Nat) :
    step P 0 (pt P s t) = pt P s (t + 1) := A.add_assoc ..

private theorem immobile {s a v : Vertex A} (C : CosetChart A s a)
    (hv : InDirection A s v) (x : Vertex A) : C.label (A.add x v) = C.label x :=
  ((C.same x _).mpr ⟨v, hv, rfl⟩).symm

private theorem baseIn {P : Triple A S} (M : Board P) (s : Row) :
    InDirection A (P.dir 1) (base P s) := by
  cases s with
  | x => exact directionZero A _
  | y => exact directionSelf A _
  | z => exact directionAdd (directionSelf A _) M.sub
  | u => exact directionAdd (directionSelf A _) (directionSelf A _)
  | v => exact M.sub

private theorem layerPt {P : Triple A S} (M : Board P) (s : Row) (t : Nat) :
    (M.H.label (pt P s t)).val = t % M.h := by
  have e := immobile M.H (baseIn M s) (multiple A (P.dir 0) t)
  change (M.H.label (A.add (base P s) _)).val = _
  rw [A.add_comm (base P s), e, M.H.scalar, M.hs]

private theorem sheetBase {P : Triple A S} (M : Board P) (s : Row) :
    (M.K.label (base P s)).val = tag s := by
  cases s <;> simp only [base, tag, M.K.atZero, M.K.plus, M.K.atGen, M.ks, M.kc] <;> decide

private theorem sheetPt {P : Triple A S} (M : Board P) (s : Row) (t : Nat) :
    (M.K.label (pt P s t)).val = tag s :=
  (congrArg Fin.val (immobile M.K (directionMultiple (directionSelf A _) t) (base P s))).trans
    (sheetBase M s)

private theorem rowRep {P : Triple A S} (M : Board P) (s : Row) (x : Vertex A)
    (he : (M.K.label x).val = tag s) : ∃ t, t < M.q ∧ x = pt P s t := by
  obtain ⟨w, hw, e⟩ := (M.K.same _ _).mp (Fin.ext ((sheetBase M s).trans he.symm))
  have qpos : 0 < M.q := by have := M.five; have := M.wide; omega
  obtain ⟨i, hi⟩ := (directionRepresentatives qpos M.ret w).mp hw
  exact ⟨i.val, i.isLt, e.symm.trans (congrArg (A.add (base P s)) hi)⟩

private def colour : Bool → Fin 3
  | false => 1
  | true => 2

private def offset : Bool → Nat
  | false => 0
  | true => 1

private def lower (p : Bool) (r : Nat) : Row :=
  if p then (if r = 1 then .x else .y) else (if r = 1 then .y else .x)

private def upper (p : Bool) (r : Nat) : Row :=
  if p then (if r = 1 then .v else .z) else (if r = 1 then .u else .y)

private def col (h : Nat) (p : Bool) (r : Nat) := threeSheetCut h r + offset p

private def origin (P : Triple A S) (h : Nat) (p : Bool) (r : Nat) :=
  pt P (lower p r) (col h p r)

private theorem cross (P : Triple A S) (p : Bool) (r t : Nat) :
    step P (colour p) (pt P (lower p r) t) = pt P (upper p r) t := by
  cases p <;> by_cases e : r = 1 <;>
    simp only [lower, upper, e, Bool.false_eq_true, ↓reduceIte, colour, pt, base, step,
      A.zero_add] <;> first | exact rectangle A .. | exact A.add_comm ..

private abbrev Slot := Row × Nat

private def Uses (h : Nat) (p : Bool) (r : Nat) (d : Fin 3) (m : Slot) :=
  let t := col h p r
  (d = colour p ∧ (m = (lower p r, t) ∨ m = (lower p r, t + 1))) ∨
  (d = 0 ∧ (m = (lower p r, t) ∨ m = (upper p r, t)))

private def Allowed (h : Nat) (m : Slot) :=
  (m.1 = .u → m.2 = h + 1) ∧ (m.1 = .v → m.2 = h + 2)

private theorem usesBound {h r : Nat} {p : Bool} {d : Fin 3} {m : Slot}
    (hr : r + 1 < h) (e : Uses h p r d m) :
    Allowed h m ∧ m.2 ≤ 2 * h := by
  have t : threeSheetCut h r ≤ 2 * h - 2 := by unfold threeSheetCut; split <;> omega
  have special : threeSheetCut h 1 = h + 1 := rfl
  rcases e with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ <;>
    cases p <;> by_cases one : r = 1 <;>
    simp [Allowed, lower, upper, col, offset, one, special] <;> omega

private theorem usesUnique {h r s : Nat} {p u : Bool} {d : Fin 3} {m : Slot}
    (odd : h % 2 = 1) (hr : r + 1 < h) (hs : s + 1 < h)
    (e : Uses h p r d m) (f : Uses h u s d m) : p = u ∧ r = s := by
  have even (n : Nat) : threeSheetCut h n % 2 = 0 := by
    unfold threeSheetCut
    split <;> omega
  have inj (v : threeSheetCut h r = threeSheetCut h s) : r = s :=
    (threeSheetResidue hr).symm.trans ((congrArg (fun t => t % h) v).trans (threeSheetResidue hs))
  have info {k i} (w : Uses h k i d m) :
      (d = colour k ∧ col h k i ≤ m.2 ∧ m.2 ≤ col h k i + 1) ∨
      (d = 0 ∧ m.2 = col h k i) := by
    rcases w with ⟨de, rfl | rfl⟩ | ⟨de, rfl | rfl⟩
    · exact Or.inl ⟨de, Nat.le_refl _, Nat.le_succ _⟩
    · exact Or.inl ⟨de, Nat.le_succ _, Nat.le_refl _⟩
    · exact Or.inr ⟨de, rfl⟩
    · exact Or.inr ⟨de, rfl⟩
  have ei := info e
  have fi := info f
  have er := even r
  have es := even s
  cases p <;> cases u <;>
    simp only [colour, col, offset, Nat.add_zero] at ei fi <;>
    rcases ei with ⟨ed, ea, eb⟩ | ⟨ed, ea⟩ <;>
    rcases fi with ⟨fd, fa, fb⟩ | ⟨fd, fa⟩ <;>
    first | exact ⟨rfl, inj (by omega)⟩ | exfalso; omega

private theorem cellUnique {P : Triple A S} (M : Board P) {m n : Slot}
    (am : Allowed M.h m) (an : Allowed M.h n) (bm : m.2 < M.q) (bn : n.2 < M.q)
    (e : pt P m.1 m.2 = pt P n.1 n.2) : m = n := by
  obtain ⟨r, i⟩ := m
  obtain ⟨s, j⟩ := n
  change pt P r i = pt P s j at e
  have tags := (sheetPt M r i).symm.trans ((congrArg (fun x => (M.K.label x).val) e).trans
    (sheetPt M s j))
  have residues := (layerPt M r i).symm.trans ((congrArg (fun x => (M.H.label x).val) e).trans
    (layerPt M s j))
  have diff : (M.h + 1) % M.h ≠ (M.h + 2) % M.h := by
    have hh := M.five
    rw [Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < M.h),
      Nat.mod_eq_of_lt (by omega : 2 < M.h)]
    decide
  have alternatives : ∀ r s : Row, tag r = tag s →
      r = s ∨ (r = .u ∧ s = .v) ∨ (r = .v ∧ s = .u) := by
    intro leftRow rightRow
    cases leftRow <;> cases rightRow <;> decide
  rcases alternatives r s tags with rs | ⟨ru, sv⟩ | ⟨rv, su⟩
  · subst s
    have he := @multipleInjective A (P.dir 0) M.q M.least
      ⟨i, bm⟩ ⟨j, bn⟩ (A.add_left_cancel e)
    exact congrArg (fun k : Nat => (r, k)) (congrArg Fin.val he)
  · exact False.elim (diff (by simpa only [show i = M.h + 1 from am.1 ru,
      show j = M.h + 2 from an.2 sv] using residues))
  · exact False.elim (diff (by simpa only [show i = M.h + 2 from am.2 rv,
      show j = M.h + 1 from an.1 su] using residues.symm))

private abbrev BH (P : Triple A S) (h : Nat) (p : Bool) (r : Nat) :=
  Hit P (colour p) 0 (origin P h p r)

private theorem hitSlot (P : Triple A S) (h : Nat) (p : Bool) (r : Nat) (d : Fin 3)
    (x : Vertex A) : BH P h p r d x ↔
      ∃ m : Slot, Uses h p r d m ∧ x = pt P m.1 m.2 := by
  simp only [BH, Hit, origin, forward, cross]
  constructor
  · rintro (⟨hd, e | e⟩ | ⟨hd, e | e⟩)
    · exact ⟨_, Or.inl ⟨hd, Or.inl rfl⟩, e⟩
    · exact ⟨_, Or.inl ⟨hd, Or.inr rfl⟩, e⟩
    · exact ⟨_, Or.inr ⟨hd, Or.inl rfl⟩, e⟩
    · exact ⟨_, Or.inr ⟨hd, Or.inr rfl⟩, e⟩
  · rintro ⟨m, hm, e⟩
    rcases hm with ⟨hd, rfl | rfl⟩ | ⟨hd, rfl | rfl⟩
    · exact Or.inl ⟨hd, Or.inl e⟩
    · exact Or.inl ⟨hd, Or.inr e⟩
    · exact Or.inr ⟨hd, Or.inl e⟩
    · exact Or.inr ⟨hd, Or.inr e⟩

private theorem disjointHits {P : Triple A S} (M : Board P) {p u : Bool} {r s : Nat}
    (hr : r + 1 < M.h) (hs : s + 1 < M.h) {d : Fin 3} {x : Vertex A}
    (e : BH P M.h p r d x) (f : BH P M.h u s d x) : p = u ∧ r = s := by
  obtain ⟨m, hm, em⟩ := (hitSlot ..).mp e
  obtain ⟨n, hn, en⟩ := (hitSlot ..).mp f
  obtain ⟨am, bm⟩ := usesBound hr hm
  obtain ⟨an, bn⟩ := usesBound hs hn
  have wide := M.wide
  have hh := M.five
  have eq := cellUnique M am an (by omega) (by omega) (em.symm.trans en)
  exact usesUnique M.odd hr hs hm (eq.symm ▸ hn)

private def fibreOrigin {P : Triple A S} (M : Board P) (t : Fin M.H.size) :=
  A.add (A.neg (P.dir 2)) (pt P .x (2 * M.h + t.val))

private theorem fibreEnd {P : Triple A S} (M : Board P) (t : Fin M.H.size) :
    step P 2 (fibreOrigin M t) = pt P .x (2 * M.h + t.val) := by
  unfold step fibreOrigin
  rw [rectangle A, A.add_left_neg, A.zero_add]

private theorem fibreHere {P : Triple A S} (M : Board P) (t : Fin M.H.size) :
    M.H.label (fibreOrigin M t) = t := by
  have hb : t.val < M.h := Nat.lt_of_lt_of_le t.isLt (Nat.le_of_eq M.hs)
  apply Fin.ext
  rw [← immobile M.H M.sub (fibreOrigin M t)]
  change (M.H.label (step P 2 (fibreOrigin M t))).val = t.val
  rw [fibreEnd, layerPt, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem fibreSheet {P : Triple A S} (M : Board P) (t : Fin M.H.size) :
    (M.K.label (fibreOrigin M t)).val = 2 ∧
    (M.K.label (step P 1 (fibreOrigin M t))).val = 3 := by
  let z := fibreOrigin M t
  have e : (M.K.label (A.add z (P.dir 2))).val = 0 :=
    (congrArg (fun x => (M.K.label x).val) (fibreEnd M t)).trans (sheetPt M .x _)
  have lt : (M.K.label z).val < 4 :=
    Nat.lt_of_lt_of_le (M.K.label z).isLt (Nat.le_of_eq M.ks)
  simp only [M.K.plus, M.kc, M.ks] at e
  have k : (M.K.label z).val = 2 := by omega
  refine ⟨k, ?_⟩
  change (M.K.label (A.add z (P.dir 1))).val = 3
  rw [M.K.plus, k, M.K.atGen, M.ks]

private theorem twoClasses {P : Triple A S} (M : Board P) {z x : Vertex A}
    (h : InSameCoset A (P.dir 1) z x) :
    InSameCoset A (P.dir 2) z x ∨
    InSameCoset A (P.dir 2) (step P 1 (step P 2 z)) x := by
  let b := P.dir 1
  let c := P.dir 2
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨m, ⟨mp, mz⟩, _⟩ := periodExists A b
  obtain ⟨i, hi⟩ := (directionRepresentatives mp mz u).mp hu
  rw [hi] at e
  let k := i.val / 2
  let w := multiple A b (2 * k)
  have dbl : multiple A b 2 = A.add b b := by simp [multiple, A.zero_add]
  have hw : InDirection A c w := by
    change InDirection A c (multiple A b (2 * k))
    rw [← multipleMul, dbl]
    exact directionMultiple M.twice k
  by_cases he : i.val % 2 = 0
  · have eq : i.val = 2 * k := by dsimp [k]; omega
    rw [eq] at e
    exact Or.inl ⟨w, hw, e⟩
  · have eq : i.val = 2 * k + 1 := by dsimp [k]; omega
    have path : InSameCoset A c (A.add z b) x := by
      refine ⟨w, hw, ?_⟩
      rw [eq] at e
      change A.add z (A.add w b) = x at e
      exact (A.add_assoc z b w).trans ((congrArg (A.add z) (A.add_comm b w)).trans e)
    refine Or.inr (cosetTrans (cosetSymm ?_) path)
    exact ⟨c, directionSelf A c, rectangle A z b c⟩

private theorem fibreFactors {P : Triple A S} (M : Board P) :
    ∃ F : Factors (CayleyAdj A S.gens),
      (∀ p x y, Walk (F.edge (colour p)) x y ↔ InSameCoset A (P.dir 1) x y) ∧
      (∀ x, Own P F 0 0 x) ∧
      ∀ p r, r + 1 < M.h → ∀ d x, BH P M.h p r d x → Own P F d d x := by
  let I := initial (dirs P)
  let z := fibreOrigin M
  have ne : (1 : Fin 3) ≠ 2 := by decide
  let ok (t : Fin M.H.size) (d x) (_ : Hit P 1 2 (z t) d x) : Own P I d d x := Or.inl rfl
  let Q t := face P I ne (z t) (ok t)
  have corners (t) : M.H.label (Q t).a = t ∧ M.H.label (Q t).b = t ∧
      M.H.label (Q t).c = t ∧ M.H.label (Q t).d = t := by
    dsimp only [Q, face, step]
    simp only [immobile M.H (directionSelf A (P.dir 1)), immobile M.H M.sub,
      z, fibreHere, and_self]
  let F := ZeroInv.Closure.switchLayers M.H.label Q corners
  have hb (t) := localFace P (Q t) M.H.label rfl rfl
    (fun {_ _} h => (M.H.same ..).mpr h) ((corners t).1.trans (corners t).2.2.1.symm)
    (fun _ e => Or.inl ((M.H.same ..).mp e.symm))
  have inc {x y} (h : InSameCoset A (P.dir 2) x y) : InSameCoset A (P.dir 1) x y := by
    obtain ⟨w, hw, e⟩ := h
    exact ⟨w, directionTrans M.sub hw, e⟩
  have hc (t) := localFace P (turned (Q t)) M.H.label rfl (rectangle A ..)
    (fun {_ _} h => (M.H.same ..).mpr (inc h)) ((corners t).1.trans (corners t).2.2.1.symm)
    (fun _ e => twoClasses M ((M.H.same ..).mp e.symm))
  have untouched (d x) (free : ¬ Hit P 1 2 (z (M.H.label x)) d x) : Own P F d d x :=
    ((Q (M.H.label x)).offBorder (fun e => free
      ((rim P I ne (z (M.H.label x)) (ok (M.H.label x)) d x).mp e))).mpr (Or.inl rfl)
  have axial (x) : Own P F 0 0 x := untouched 0 x (by simp [Hit])
  refine ⟨F, ?_, axial, ?_⟩
  · intro p x y
    cases p with
    | false =>
      exact (byLayer M.H.label (fun t => (Q t).flip.edge 1) (fun t => (hb t).1)
        (fun t u v a b => (hb t).2 u v (a.trans (corners t).1.symm)
          (b.trans (corners t).1.symm)) x y).trans (M.H.same x y)
    | true =>
      have per (t : Fin M.H.size) : (Q t).flip.edge 2 = (turned (Q t)).flip.edge 2 :=
        turnedEq (Q t)
      exact (byLayer M.H.label (fun t => (Q t).flip.edge 2)
        (fun t => by rw [per t]; exact (hc t).1)
        (fun t u v a b => by
          rw [per t]
          exact (hc t).2 u v (a.trans (corners t).1.symm) (b.trans (corners t).1.symm))
        x y).trans (M.H.same x y)
  · intro p r hr d x h
    rcases h with ⟨rfl, hx⟩ | ⟨rfl, _⟩
    · let t := M.H.label x
      obtain ⟨n, xe, cols⟩ : ∃ n, x = pt P (lower p r) n ∧
          (n = col M.h p r ∨ n = col M.h p r + 1) := by
        rcases hx with e | e
        · exact ⟨_, e, Or.inl rfl⟩
        · exact ⟨_, e.trans (forward ..), Or.inr rfl⟩
      have sh : (M.K.label x).val = 0 ∨ (M.K.label x).val = 1 := by
        rw [xe, sheetPt]
        cases p <;> by_cases o : r = 1 <;> simp [lower, o, tag]
      obtain ⟨fz, fb⟩ := fibreSheet M t
      have ez : x ≠ z t := fun eq => by
        have h := congrArg (fun v => (M.K.label v).val) eq
        change (M.K.label x).val = (M.K.label (fibreOrigin M t)).val at h
        omega
      have eb : x ≠ step P 1 (z t) := fun eq => by
        have h := congrArg (fun v => (M.K.label v).val) eq
        change (M.K.label x).val = (M.K.label (step P 1 (fibreOrigin M t))).val at h
        omega
      apply untouched
      change ¬ Hit P 1 2 (z t) (colour p) x
      cases p with
      | true => simpa [Hit, colour] using And.intro ez eb
      | false =>
        have en : n < 2 * M.h := by
          have bd : threeSheetCut M.h r ≤ 2 * M.h - 2 := by
            unfold threeSheetCut
            split <;> omega
          simp only [col, offset, Nat.add_zero] at cols
          omega
        have far : x ≠ step P 2 (z t) := by
          intro eq
          have te : pt P (lower false r) n = pt P .x (2 * M.h + t.val) :=
            xe.symm.trans (eq.trans (fibreEnd M t))
          have tg := (sheetPt M _ _).symm.trans
            ((congrArg (fun v => (M.K.label v).val) te).trans (sheetPt M .x _))
          have lo : lower false r = .x := by
            by_cases o : r = 1 <;> simp [lower, o, tag] at tg ⊢
          rw [lo] at te
          have ht : t.val < M.h := Nat.lt_of_lt_of_le t.isLt (Nat.le_of_eq M.hs)
          have wide := M.wide
          have eqn := @multipleInjective A (P.dir 0) M.q M.least
            ⟨n, by omega⟩ ⟨2 * M.h + t.val, by omega⟩ (A.add_left_cancel te)
          have num := congrArg Fin.val eqn
          change n = 2 * M.h + t.val at num
          omega
        simpa [Hit, colour] using And.intro ez far
    · exact axial x

private def rank {P : Triple A S} (M : Board P) (p : Bool) (x : Vertex A) :=
  (M.H.label (A.add (A.neg (multiple A (P.dir 0) (offset p))) x)).val

private theorem rankAt {P : Triple A S} (M : Board P) (p : Bool) (s : Row) (n : Nat) :
    rank M p (pt P s (n + offset p)) = n % M.h := by
  let w := multiple A (P.dir 0) (offset p)
  have e : pt P s (n + offset p) = A.add w (pt P s n) := by
    unfold pt w
    rw [multipleAdd]
    exact (A.add_assoc (base P s) _ _).symm.trans (A.add_comm ..)
  change (M.H.label (A.add (A.neg w) _)).val = _
  rw [e, ← A.add_assoc, A.add_left_neg, A.zero_add, layerPt]

private theorem oneBand {P : Triple A S} (M : Board P) (F : Factors (CayleyAdj A S.gens))
    (p : Bool)
    (before : ∀ x y, Walk (F.edge (colour p)) x y ↔ InSameCoset A (P.dir 1) x y)
    (legal : ∀ r, r + 1 < M.h → ∀ d x, BH P M.h p r d x → Own P F d d x) :
    ∃ G : Factors (CayleyAdj A S.gens),
      (∀ x y, Walk (G.edge (colour p)) x y) ∧
      (∀ k, k ≠ colour p → k ≠ 0 → G.edge k = F.edge k) ∧
      (∀ k d x, (∀ r, r + 1 < M.h → ¬ BH P M.h p r d x) →
        (Own P G k d x ↔ Own P F k d x)) ∧
      ∀ r, r + 1 < M.h → ∀ d x, BH P M.h p r d x →
        Own P G (if d = colour p then 0 else colour p) d x := by
  have ne : colour p ≠ 0 := by cases p <;> decide
  have old (x y) : Walk (F.edge (colour p)) x y ↔ rank M p x = rank M p y := by
    rw [before, ← translateCoset (P.dir 1) (A.neg (multiple A (P.dir 0) (offset p))) x y,
      ← M.H.same]
    exact ⟨fun e => congrArg Fin.val e, fun e => Fin.ext e⟩
  have ends (r : Nat) (hr : r < M.h - 1) :
      rank M p (origin P M.h p r) = r ∧
      rank M p (step P (colour p) (step P 0 (origin P M.h p r))) = r + 1 := by
    have residue := threeSheetResidue (h := M.h) (i := r) (by omega)
    have hh := M.five
    refine ⟨(rankAt M p _ _).trans residue, ?_⟩
    unfold origin
    rw [forward, cross, show col M.h p r + 1 = (threeSheetCut M.h r + 1) + offset p by
      unfold col; omega, rankAt, Nat.add_mod, residue,
      Nat.mod_eq_of_lt (by omega : 1 < M.h), Nat.mod_eq_of_lt (by omega : r + 1 < M.h)]
  obtain ⟨G, comp, other, keep, painted⟩ := strip P F ne (origin P M.h p) (rank M p)
    (M.h - 1) old ends (fun r hr => legal r (by omega))
    (fun r hr s hs _ _ u v => (disjointHits M (by omega : r + 1 < M.h)
      (by omega : s + 1 < M.h) u v).2)
  have lt (x) : rank M p x < M.h := Nat.lt_of_lt_of_le
    (M.H.label (A.add (A.neg (multiple A (P.dir 0) (offset p))) x)).isLt (Nat.le_of_eq M.hs)
  exact ⟨G, fun x y => (comp x y).mpr (by have := lt x; have := lt y; omega),
    other, fun k d x he => keep k d x (fun r hr => he r (by omega)),
    fun r hr => painted r (by omega)⟩

private theorem allBands {P : Triple A S} (M : Board P) :
    ∃ F : Factors (CayleyAdj A S.gens),
      (∀ p x y, Walk (F.edge (colour p)) x y) ∧
      (∀ x, (∀ p r, r + 1 < M.h → ¬ BH P M.h p r 0 x) → Own P F 0 0 x) ∧
      ∀ p r, r + 1 < M.h → ∀ x,
        (x = origin P M.h p r ∨ x = step P 0 (origin P M.h p r)) →
        Own P F 0 (colour p) x := by
  obtain ⟨I, comp, clearA, legal⟩ := fibreFactors M
  obtain ⟨G, bg, og, kg, pg⟩ := oneBand M I false (comp false) (legal false)
  have clear {r s d x} (hr : r + 1 < M.h) (hs : s + 1 < M.h)
      (u : BH P M.h true s d x) (v : BH P M.h false r d x) : False :=
    Bool.noConfusion (disjointHits M hs hr u v).1
  have cg : ∀ x y, Walk (G.edge (colour true)) x y ↔ InSameCoset A (P.dir 1) x y := by
    rw [og (colour true) (by decide) (by decide)]
    exact comp true
  obtain ⟨F, cf, of', kf, pf⟩ := oneBand M G true cg (fun r hr d x h =>
    (kg d d x (fun s hs => clear hs hr h)).mpr (legal true r hr d x h))
  refine ⟨F, ?_, fun x no => (kf 0 0 x (no true)).mpr
    ((kg 0 0 x (no false)).mpr (clearA x)), ?_⟩
  · intro p
    cases p with
    | true => exact cf
    | false =>
      rw [of' (colour false) (by decide) (by decide)]
      exact bg
  · intro p r hr x hx
    have hit : BH P M.h p r (colour p) x := Or.inl ⟨rfl, hx⟩
    cases p with
    | true => exact pf r hr (colour true) x hit
    | false =>
      apply (kf 0 (colour false) x (fun s hs u => clear hr hs u hit)).mpr
      exact pg r hr (colour false) x hit

private def First (h t : Nat) := ∃ r, r + 1 < h ∧ r ≠ 1 ∧ t = threeSheetCut h r
private def Second (h t : Nat) := ∃ r, r + 1 < h ∧ r ≠ 1 ∧ t = threeSheetCut h r + 1

private def mayCut (h : Nat) : Row → Nat → Prop
  | .x, t => First h t ∨ t = h + 2
  | .y, t => First h t ∨ Second h t ∨ t = h + 1
  | .z, t => Second h t
  | .u, _ | .v, _ => True

private theorem axialMark {h r t : Nat} {s : Row} {p : Bool}
    (hr : r + 1 < h) (eq : t = col h p r) (row : s = lower p r ∨ s = upper p r) :
    mayCut h s t := by
  subst t
  have one : threeSheetCut h 1 = h + 1 := rfl
  by_cases er : r = 1
  · subst r
    cases p <;> rcases row with rfl | rfl <;> simp [lower, upper, col, offset, one, mayCut]
  · have b : First h (threeSheetCut h r) := ⟨r, hr, er, rfl⟩
    have c : Second h (threeSheetCut h r + 1) := ⟨r, hr, er, rfl⟩
    cases p <;> rcases row with rfl | rfl <;>
      simp [lower, upper, er, col, offset, mayCut, b, c]

private theorem axialClear {P : Triple A S} (M : Board P) (s : Row) (t : Nat) (ht : t < M.q)
    (no : ¬ mayCut M.h s t) (p : Bool) (r : Nat) (hr : r + 1 < M.h) :
    ¬ BH P M.h p r 0 (pt P s t) := by
  intro hit
  obtain ⟨m, hm, e⟩ := (hitSlot ..).mp hit
  obtain ⟨am, bm⟩ := usesBound hr hm
  have good : Allowed M.h (s, t) := by cases s <;> simp [Allowed, mayCut] at no ⊢
  have eq := cellUnique M good am ht (by have := M.wide; have := M.five; omega) e
  rw [← eq] at hm
  have nz : (0 : Fin 3) ≠ colour p := by cases p <;> decide
  rcases hm with ⟨bad, _⟩ | ⟨_, h⟩
  · exact nz bad
  · rcases h with w | w
    · exact no (axialMark (p := p) hr (congrArg Prod.snd w) (Or.inl (congrArg Prod.fst w)))
    · exact no (axialMark (p := p) hr (congrArg Prod.snd w) (Or.inr (congrArg Prod.fst w)))

private theorem twoHits {P : Triple A S} (M : Board P) {v : Vertex A} {p : Bool} {r : Nat}
    (hs : (M.K.label v).val = 2) (hit : BH P M.h p r 0 v) :
    v = pt P .u (M.h + 1) ∨ v = pt P .v (M.h + 2) := by
  have nz : (0 : Fin 3) ≠ colour p := by cases p <;> decide
  have hit' : v = pt P (lower p r) (col M.h p r) ∨ v = pt P (upper p r) (col M.h p r) := by
    rcases hit with ⟨bad, _⟩ | ⟨_, e⟩
    · exact (nz bad).elim
    · simpa only [origin, cross] using e
  have one : threeSheetCut M.h 1 = M.h + 1 := rfl
  rcases hit' with rfl | rfl <;> rw [sheetPt] at hs <;> cases p <;>
    by_cases e : r = 1 <;> simp [lower, upper, tag, e, col, offset, one] at hs ⊢

private theorem alongCoset {a w x : Vertex A} (N : Vertex A → Prop)
    (atW : N w) (advance : ∀ z, InSameCoset A a w z → N z → N (A.add z a))
    (h : InSameCoset A a w x) : N x := by
  obtain ⟨v, hv, e⟩ := h
  obtain ⟨q, ⟨qp, qz⟩, _⟩ := periodExists A a
  obtain ⟨i, ei⟩ := (directionRepresentatives qp qz v).mp hv
  have run (n : Nat) : N (A.add w (multiple A a n)) := by
    induction n with
    | zero => simpa only [multiple, A.add_zero] using atW
    | succ n ih =>
      change N (A.add w (A.add (multiple A a n) a))
      rw [← A.add_assoc]
      exact advance _ ⟨_, directionMultiple (directionSelf A a) n, rfl⟩ ih
  rw [← e, ei]
  exact run i.val

private theorem rails {T : Type} {q : Nat} (pos : 0 < q)
    (X Y Z : Nat → T) (K L : Nat → Prop)
    (wrap : X q = X 0 ∧ Y q = Y 0) (start : K 0)
    (gap : ∀ t, t < q → L t → ¬ K t)
    (following : ∀ t, t < q → K t → t + 1 < q ∧ L (t + 1))
    (meet : ∀ t, t < q → K t ∨ L t → X t = Y t)
    (side : ∀ t, L t → Y t = Z t ∧ Y (t + 1) = Z (t + 1))
    (xx : ∀ t, t < q → ¬ K t → X t = X (t + 1))
    (yy : ∀ t, t < q → ¬ K t → ¬ L t → Y t = Y (t + 1))
    (zz : ∀ t, t < q → ¬ L t → Z t = Z (t + 1)) :
    ∀ t, t < q → X t = Z 0 ∧ Y t = Z 0 ∧ Z t = Z 0 := by
  have mates (t : Nat) (ht : t ≤ q) : X t = Y t := by
    have back (d : Nat) (bd : d ≤ q) : X (q - d) = Y (q - d) := by
      induction d with
      | zero => simpa only [Nat.sub_zero, wrap.1, wrap.2] using meet 0 pos (Or.inl start)
      | succ d ih =>
        let n := q - (d + 1)
        have hn : n < q := by dsimp [n]; omega
        by_cases h : K n ∨ L n
        · exact meet n hn h
        · have nk : ¬ K n := fun w => h (Or.inl w)
          have nl : ¬ L n := fun w => h (Or.inr w)
          have e := ih (by omega : d ≤ q)
          rw [show q - d = n + 1 by dsimp [n]; omega] at e
          exact (xx n hn nk).trans (e.trans (yy n hn nk nl).symm)
    simpa only [Nat.sub_sub_self ht] using back (q - t) (Nat.sub_le ..)
  have spine (t : Nat) (ht : t ≤ q) : Z t = Z 0 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have lt : t < q := by omega
      have link : Z t = Z (t + 1) := by
        by_cases cut : L t
        · obtain ⟨l, r⟩ := side t cut
          exact l.symm.trans ((mates t (by omega)).symm.trans
            ((xx t lt (gap t lt cut)).trans ((mates (t + 1) ht).trans r)))
        · exact zz t lt cut
      exact link.symm.trans (ih (by omega))
  have atCut (t : Nat) (ht : t < q) (cut : K t) : X (t + 1) = Z 0 := by
    obtain ⟨bd, l⟩ := following t ht cut
    exact (mates (t + 1) (Nat.le_of_lt bd)).trans
      ((side (t + 1) l).1.trans (spine (t + 1) (Nat.le_of_lt bd)))
  have after (t : Nat) (ht : t < q) : X (t + 1) = Z 0 := by
    induction t with
    | zero => exact atCut 0 pos start
    | succ t ih =>
      by_cases k : K (t + 1)
      · exact atCut _ ht k
      · exact (xx _ ht k).symm.trans (ih (by omega))
  intro t ht
  have x : X t = Z 0 := by
    cases t with
    | zero =>
      have e := after (q - 1) (by omega)
      simpa only [show q - 1 + 1 = q by omega, wrap.1] using e
    | succ t => exact after t (by omega)
  exact ⟨x, (mates t (by omega)).symm.trans x, spine t (by omega)⟩

private theorem boardDecomp {P : Triple A S} (M : Board P) : HasThreeHamiltonDecomp A S := by
  obtain ⟨F, horiz, keep, put⟩ := allBands M
  apply F.toDecomp A.order_pos
  intro d x y
  rcases finThree d with rfl | rfl | rfl
  · let f (v : Vertex A) := Walk (F.edge 0) x v
    let V (s : Row) (n : Nat) := f (pt P s n)
    have inv {v w : Vertex A} (e : F.edge 0 v w) : f v = f w :=
      propext ⟨fun t => .join t (.edge e), fun t => .join t (.back (.edge e))⟩
    have raw (s t) (ht : t < M.q) (no : ¬ mayCut M.h s t) : V s t = V s (t + 1) :=
      (inv (keep _ (axialClear M s t ht no))).trans (congrArg f (forward ..))
    have edges (p r) (hr : r + 1 < M.h) :
        V (lower p r) (col M.h p r) = V (upper p r) (col M.h p r) ∧
        V (lower p r) (col M.h p r + 1) = V (upper p r) (col M.h p r + 1) := by
      have l := inv (put p r hr _ (Or.inl rfl))
      have u := inv (put p r hr _ (Or.inr rfl))
      simpa only [origin, forward, cross, V] using And.intro l u
    have fb {t} (w : First M.h t) : V .x t = V .y t ∧ V .x (t + 1) = V .y (t + 1) := by
      obtain ⟨r, hr, ne, rfl⟩ := w
      simpa [lower, upper, ne, col, offset] using edges false r hr
    have sc (t) (w : Second M.h t) : V .y t = V .z t ∧ V .y (t + 1) = V .z (t + 1) := by
      obtain ⟨r, hr, ne, rfl⟩ := w
      simpa [lower, upper, ne, col, offset] using edges true r hr
    have hh := M.five
    have wide := M.wide
    have t1 : threeSheetCut M.h 1 = M.h + 1 := rfl
    have t3 : threeSheetCut M.h 3 = M.h + 3 := rfl
    have specialB : V .y (M.h + 1) = V .u (M.h + 1) ∧ V .y (M.h + 2) = V .u (M.h + 2) := by
      simpa [lower, upper, col, offset, t1] using edges false 1 (by omega)
    have specialC : V .x (M.h + 2) = V .v (M.h + 2) ∧ V .x (M.h + 3) = V .v (M.h + 3) := by
      simpa [lower, upper, col, offset, t1] using edges true 1 (by omega)
    have first3 : First M.h (M.h + 3) := ⟨3, by omega, by decide, t3.symm⟩
    have nextEdge : V .y (M.h + 2) = V .y (M.h + 3) := by
      apply raw .y (M.h + 2) (by omega)
      rintro (⟨r, hr, _, e⟩ | ⟨r, hr, ne, e⟩ | bad)
      · unfold threeSheetCut at e
        split at e <;> omega
      · have eq : threeSheetCut M.h r = M.h + 1 := by omega
        have res := threeSheetResidue (h := M.h) hr
        rw [eq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < M.h)] at res
        exact ne res.symm
      · omega
    have heads : V .v (M.h + 3) = V .u (M.h + 2) :=
      specialC.2.symm.trans ((fb first3).1.trans (nextEdge.symm.trans specialB.2))
    let anchor := pt P .u (M.h + 2)
    have middle (w : Vertex A) (hw : (M.K.label w).val = 2) : f w = f anchor := by
      refine alongCoset (a := P.dir 0) (w := anchor) (fun v => f v = f anchor) rfl ?_
        ((M.K.same ..).mp (Fin.ext ((sheetPt M .u _).trans hw.symm)))
      intro v same ih
      have sv : (M.K.label v).val = 2 :=
        (congrArg Fin.val ((M.K.same ..).mpr same)).symm.trans (sheetPt M .u _)
      by_cases b : v = pt P .u (M.h + 1)
      · change f (step P 0 v) = f anchor
        rw [b, forward]
      by_cases c : v = pt P .v (M.h + 2)
      · change f (step P 0 v) = f anchor
        rw [c, forward]
        exact heads
      · have nop (p r) (_ : r + 1 < M.h) : ¬ BH P M.h p r 0 v :=
          fun e => (twoHits M sv e).elim b c
        exact (inv (keep v nop)).symm.trans ih
    have mu (s : Row) (ts : tag s = 2) (t : Nat) : V s t = f anchor :=
      middle _ ((sheetPt M s t).trans ts)
    have fixY : V .y (M.h + 1) = V .y (M.h + 2) :=
      specialB.1.trans ((mu .u rfl _).trans ((mu .u rfl _).symm.trans specialB.2.symm))
    have fixX : V .x (M.h + 2) = V .x (M.h + 3) :=
      specialC.1.trans ((mu .v rfl _).trans ((mu .v rfl _).symm.trans specialC.2.symm))
    have wrap (s : Row) : V s M.q = V s 0 := by
      simp only [V, pt, M.ret, multiple, A.add_zero]
    have K0 : First M.h 0 := ⟨0, by omega, by decide, rfl⟩
    have result := rails (q := M.q) (by omega) (V .x) (V .y) (V .z)
      (First M.h) (Second M.h) ⟨wrap .x, wrap .y⟩ K0 (by
        rintro t _ ⟨r, hr, _, es⟩ ⟨s, hs, _, ef⟩
        exact (threeSheetGaps (i := r) (j := s) hr hs (by omega : 2 * M.h ≤ M.q)).2
          (es.symm.trans ef)) (by
        rintro t _ ⟨r, hr, ne, rfl⟩
        exact ⟨(threeSheetGaps hr hr (by omega : 2 * M.h ≤ M.q)).1, r, hr, ne, rfl⟩)
      (by
        rintro t _ (k | ⟨r, hr, ne, rfl⟩)
        · exact (fb k).1
        · exact (fb (t := threeSheetCut M.h r) ⟨r, hr, ne, rfl⟩).2)
      sc (by
        intro t ht nk
        by_cases sp : t = M.h + 2
        · exact sp.symm ▸ fixX
        · exact raw .x t ht (fun e => Or.elim e nk sp)) (by
        intro t ht nk nl
        by_cases sp : t = M.h + 1
        · exact sp.symm ▸ fixY
        · exact raw .y t ht (fun e => Or.elim e nk (fun w => Or.elim w nl sp))) (by
        intro t ht nl
        exact raw .z t ht nl)
    have midEq : f anchor = V .z 0 := specialB.2.symm.trans (result (M.h + 2) (by omega)).2.1
    have all (v : Vertex A) : f v = V .z 0 := by
      have lt : (M.K.label v).val < 4 :=
        Nat.lt_of_lt_of_le (M.K.label v).isLt (Nat.le_of_eq M.ks)
      rcases (show (M.K.label v).val = 0 ∨ (M.K.label v).val = 1 ∨
        (M.K.label v).val = 2 ∨ (M.K.label v).val = 3 by omega) with k | k | k | k
      · obtain ⟨t, ht, rfl⟩ := rowRep M .x v k
        exact (result t ht).1
      · obtain ⟨t, ht, rfl⟩ := rowRep M .y v k
        exact (result t ht).2.1
      · exact (middle v k).trans midEq
      · obtain ⟨t, ht, rfl⟩ := rowRep M .z v k
        exact (result t ht).2.2
    exact ((all x).trans (all y).symm).mp (Walk.stay x)
  · exact horiz false x y
  · exact horiz true x y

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

private theorem quotientIndex (s : Vertex A) :
    DirectionIndex A s (ZeroInv.quotient A s).B.order := by
  let Q := ZeroInv.quotient A s
  refine ⟨Q.proj, Q.onto, fun x y => (Q.same x y).trans ?_⟩
  exact ⟨fun ⟨z, h, e⟩ => ⟨z, member.mp h, e⟩,
    fun ⟨z, h, e⟩ => ⟨z, member.mpr h, e⟩⟩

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

private theorem Axis.zeroVal (X : Axis A) : (X.rep A.zero).val = 0 := by
  simpa only [multiple, Nat.zero_mod] using X.readMul 0

private theorem Axis.free (X : Axis A) (S : SixRegCayley A) : InvFree S := by
  apply invFreeOfUniqueInvolution
  have half (x : Vertex A) (hx : A.IsInvolution x) : (X.rep x).val + (X.rep x).val = A.order := by
    have nz : (X.rep x).val ≠ 0 := fun e => hx.1 ((X.right x).symm.trans
      (congrArg (multiple A X.g) e))
    have lt := (X.rep x).isLt
    have v : (X.rep (A.add x x)).val = (X.rep A.zero).val :=
      congrArg (fun t => (X.rep t).val) hx.2
    rw [X.readAdd, X.zeroVal,
      modInTwoPeriods (by omega : (X.rep x).val + (X.rep x).val < 2 * A.order)] at v
    split at v <;> omega
  intro x y hx hy
  have u := half x hx
  have v := half y hy
  have e : (X.rep x).val = (X.rep y).val := by omega
  exact (X.right x).symm.trans ((congrArg (multiple A X.g) e).trans (X.right y))

private theorem Axis.inc (X : Axis A) (s t : Vertex A) :
    InDirection A s t ↔ X.idx s ∣ X.idx t := by
  rw [X.mem]
  exact ⟨fun e => Nat.dvd_gcd (Nat.gcd_dvd_left _ _) e,
    fun e => Nat.dvd_trans e (Nat.gcd_dvd_right _ _)⟩

private theorem Axis.twice (X : Axis A) (s t : Vertex A) :
    InDirection A s (A.add t t) ↔ X.idx s ∣ 2 * X.idx t := by
  have dv : X.idx s ∣ A.order := Nat.gcd_dvd_left A.order (X.rep s).val
  rw [X.mem, X.readAdd, Nat.dvd_mod_iff dv, ← Nat.two_mul]
  exact divideDoubledIndex (u := (X.rep t).val) dv

private theorem Axis.connectedGcd (X : Axis A) (P : Triple A S) :
    Nat.gcd (Nat.gcd (X.idx (P.dir 0)) (X.idx (P.dir 1))) (X.idx (P.dir 2)) = 1 := by
  let d (i : Fin 3) := X.idx (P.dir i)
  let m := Nat.gcd (Nat.gcd (d 0) (d 1)) (d 2)
  have div (i : Fin 3) : m ∣ d i := by
    rcases finThree i with rfl | rfl | rfl
    · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    · exact Nat.gcd_dvd_right _ _
  have mn : m ∣ A.order := Nat.dvd_trans (div 0) (Nat.gcd_dvd_left _ _)
  have gens (r : Fin 6) : m ∣ (X.rep (S.gens r)).val := by
    obtain ⟨i, e | e⟩ := (P.support _).mp ⟨r, rfl⟩
    · rw [e]
      exact Nat.dvd_trans (div i) (Nat.gcd_dvd_right _ _)
    · rw [e]
      exact Nat.dvd_trans (div i) ((X.mem ..).mp (directionNeg (directionSelf A (P.dir i))))
  have all := generatedClosure S (fun u => m ∣ (X.rep u).val)
    (by rw [X.zeroVal]; exact Nat.dvd_zero _) (by
      intro u r hu
      rw [X.readAdd]
      exact (Nat.dvd_mod_iff mn).mpr (Nat.dvd_add hu (gens r)))
  have e := all (multiple A X.g 1)
  rw [X.readMul] at e
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_mod_iff mn).mp e)

private theorem fourCase (B : AlspachSixReg.ClassicalInvFreeBaselines) (X : Axis A)
    (P : Triple A S) {h : Nat} (ia : X.idx (P.dir 0) = 4)
    (ib : X.idx (P.dir 1) = h) (ic : X.idx (P.dir 2) = 2 * h)
    (five : 5 ≤ h) (odd : h % 2 = 1) : HasThreeHamiltonDecomp A S := by
  let a := P.dir 0
  let b := P.dir 1
  let c := P.dir 2
  have sub : InDirection A b c := (X.inc b c).mpr (by rw [ib, ic]; exact Nat.dvd_mul_left h 2)
  have dbl : InDirection A c (A.add b b) := (X.twice c b).mpr (by
    rw [ic, ib] <;> exact Nat.dvd_refl _)
  have rest (i : Fin 3) (ne : i ≠ 0) : InDirection A b (P.dir i) := by
    rcases finThree i with rfl | rfl | rfl
    · exact (ne rfl).elim
    · exact directionSelf A b
    · exact sub
  have span : ∀ x, PairSpan A b a x := by
    have left {v} (hv : InDirection A b v) : PairSpan A b a v :=
      ⟨v, A.zero, hv, directionZero A a, (A.add_zero v).symm⟩
    have right {v} (hv : InDirection A a v) : PairSpan A b a v :=
      ⟨A.zero, v, directionZero A b, hv, (A.zero_add v).symm⟩
    apply generatedClosure S (PairSpan A b a) (left (directionZero A b))
    intro x r hx
    apply pairSpanAdd hx
    obtain ⟨i, e | e⟩ := (P.support _).mp ⟨r, rfl⟩
    · rw [e]
      by_cases eq : i = 0
      · subst i; exact right (directionSelf A a)
      · exact left (rest i eq)
    · rw [e]
      by_cases eq : i = 0
      · subst i; exact right (directionNeg (directionSelf A a))
      · exact left (directionNeg (rest i eq))
  obtain ⟨H⟩ := cosetChartExists A b a span
  obtain ⟨K⟩ := cosetChartExists A a b (fun x => by
    obtain ⟨v, w, hv, hw, e⟩ := span x
    exact ⟨w, v, hw, hv, e.trans (A.add_comm v w)⟩)
  have ai := X.spec (P.dir 0)
  have bi := X.spec (P.dir 1)
  rw [ia] at ai
  rw [ib] at bi
  have ks := indexUnique K.index ai
  have hs := indexUnique H.index bi
  obtain ⟨L, ⟨lp, lz⟩, lm⟩ := periodExists A b
  by_cases small : L ≤ 16
  · obtain ⟨j, ej⟩ := (P.support a).mpr ⟨0, Or.inl rfl⟩
    apply smallCyclicComplement S B a b ⟨j, ej⟩ (ej ▸ P.free j) lp small lz
    intro r hp hn
    obtain ⟨i, e | e⟩ := (P.support _).mp ⟨r, rfl⟩
    · exact e.symm ▸ rest i (fun w => hp (e.trans (congrArg P.dir w)))
    · exact e.symm ▸ directionNeg (rest i (fun w => hn
        (e.trans (congrArg (fun t => A.neg (P.dir t)) w))))
  obtain ⟨q, ⟨qp, qz⟩, qm⟩ := periodExists A a
  have bc := countIndex bi lp lz lm
  have ac := countIndex ai qp qz qm
  have wide : 3 * h ≤ q := by
    have e := Nat.mul_le_mul_left h (show 12 ≤ L by omega)
    rw [bc] at e
    omega
  have nonzero : (K.label c).val ≠ 0 := by
    intro e
    have inc := cosetZero.mp ((K.same A.zero c).mp (Fin.ext (K.atZero.trans e.symm)))
    have v := (X.inc a c).mp inc
    rw [ia, ic] at v
    omega
  have inK : InDirection A a (A.add c c) := (X.twice a c).mpr (by
    rw [ia, ic]
    exact ⟨h, by omega⟩)
  have e := congrArg Fin.val ((K.same A.zero _).mpr (cosetZero.mpr inK))
  simp only [K.atZero, K.plus, ks] at e
  have lt : (K.label c).val < 4 := Nat.lt_of_lt_of_le (K.label c).isLt (Nat.le_of_eq ks)
  have kc : (K.label c).val = 2 := by omega
  exact boardDecomp (P := P) ⟨h, q, five, odd, wide, qz, qm, H, K, hs, ks, kc, sub, dbl⟩

private def pick (a b c i : Fin 3) : Fin 3 := if i = 0 then a else if i = 1 then b else c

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

private theorem sortDirs (D : Directions A S) (f : Vertex A → Nat) :
    ∃ E : Directions A S, f (E.dir 0) ≤ f (E.dir 1) ∧ f (E.dir 1) ≤ f (E.dir 2) := by
  let g (i : Fin 3) := f (D.dir i)
  have take (i j k : Fin 3) (p : IsBijective (pick i j k)) (ij : g i ≤ g j) (jk : g j ≤ g k) :
      ∃ E : Directions A S, f (E.dir 0) ≤ f (E.dir 1) ∧ f (E.dir 1) ≤ f (E.dir 2) :=
    ⟨reorder D _ p, ij, jk⟩
  by_cases p : g 0 ≤ g 1 <;> by_cases q : g 1 ≤ g 2 <;> by_cases r : g 0 ≤ g 2
  all_goals first
    | exact take 0 1 2 (by unfold IsBijective; decide) (by omega) (by omega)
    | exact take 0 2 1 (by unfold IsBijective; decide) (by omega) (by omega)
    | exact take 1 0 2 (by unfold IsBijective; decide) (by omega) (by omega)
    | exact take 1 2 0 (by unfold IsBijective; decide) (by omega) (by omega)
    | exact take 2 0 1 (by unfold IsBijective; decide) (by omega) (by omega)
    | exact take 2 1 0 (by unfold IsBijective; decide) (by omega) (by omega)

private abbrev Given (n : Nat) := ∀ (A : FinAbelianGroup) (S : SixRegCayley A),
  ZeroInv.CyclicGroup A → ∀ (D : Directions A S) (i : Fin 3),
    DirectionIndex A (D.dir i) n → HasThreeHamiltonDecomp A S

private theorem finish (B : AlspachSixReg.ClassicalInvFreeBaselines) (two : Given 2)
    (three : Given 3) (hc : ZeroInv.CyclicGroup A) : HasThreeHamiltonDecomp A S := by
  classical
  obtain ⟨X⟩ := axisExists hc
  have free := X.free S
  by_cases odd : A.order % 2 = 1
  · exact B.wlk09 A S free odd
  obtain ⟨I⟩ := ZeroInv.directionsExist A S (fun r h => free r h.2)
  obtain ⟨D, ab, bc⟩ := sortDirs I X.idx
  let d (i : Fin 3) := X.idx (D.dir i)
  have spec (i : Fin 3) : DirectionIndex A (D.dir i) (d i) := X.spec _
  by_cases one : ∃ i, d i = 1
  · obtain ⟨i, hi⟩ := one
    apply B.dean06 A S (D.dir i) free (D.named i)
    intro x
    apply (X.mem _ _).mpr
    change d i ∣ (X.rep x).val
    rw [hi] <;> exact Nat.one_dvd _
  by_cases small : ∃ i, d i = 2
  · obtain ⟨i, hi⟩ := small
    have idx := spec i
    rw [hi] at idx
    exact two A S hc D i idx
  by_cases med : ∃ i, d i = 3
  · obtain ⟨i, hi⟩ := med
    have idx := spec i
    rw [hi] at idx
    exact three A S hc D i idx
  have large (i : Fin 3) : 4 ≤ d i := by
    have pos : 0 < d i := Nat.gcd_pos_of_pos_left _ A.order_pos
    have a : d i ≠ 1 := fun e => one ⟨i, e⟩
    have b : d i ≠ 2 := fun e => small ⟨i, e⟩
    have c : d i ≠ 3 := fun e => med ⟨i, e⟩
    omega
  by_cases doneH : HasThreeHamiltonDecomp A S
  · exact doneH
  have arrow (i : Fin 3) : ∃ k, k ≠ i ∧ d i ∣ 2 * d k := by
    apply Classical.byContradiction
    intro no
    apply doneH
    apply B.westlund14 A S _ _ free (by omega) (D.named i) (spec i) (large i)
    intro x gen hp hn hit
    obtain ⟨k, e | e⟩ := ((triple D).support x).mp gen
    · change x = D.dir k at e
      rw [e] at hit
      exact no ⟨k, fun h => hp (e.trans (congrArg D.dir h)), (X.twice _ _).mp hit⟩
    · change x = A.neg (D.dir k) at e
      have hh : InDirection A (D.dir i) (A.add (D.dir k) (D.dir k)) := by
        simpa only [e, A.neg_add, A.neg_neg] using directionNeg hit
      exact no ⟨k, fun h => hn (e.trans (congrArg (fun j => A.neg (D.dir j)) h)),
        (X.twice _ _).mp hh⟩
  have pair (i j k : Fin 3) (cover : ∀ t : Fin 3, t ≠ i → t = j ∨ t = k) :
      d i ∣ 2 * d j ∨ d i ∣ 2 * d k := by
    obtain ⟨t, ne, hit⟩ := arrow i
    rcases cover t ne with rfl | rfl
    · exact Or.inl hit
    · exact Or.inr hit
  obtain ⟨da, five, od, dc⟩ := largeIndexPattern (large 0) ab bc (X.connectedGcd (triple D))
    (pair 0 1 2 (by decide)) (pair 1 0 2 (by decide)) (pair 2 0 1 (by decide))
  exact fourCase B X (triple D) da rfl dc five od

end FourSheet

open AlspachSixReg renaming ClassicalInvFreeBaselines → SectionFour.ClassicalInvFreeBaselines in
theorem section4_circulants_of_gcd2_gcd3
    (B : SectionFour.ClassicalInvFreeBaselines)
    (hgcd2 : ∀ (A : FinAbelianGroup) (S : SixRegCayley A),
      ZeroInv.CyclicGroup A →
      ∀ (D : ZeroInv.Directions A S) (i : Fin 3),
        SectionFour.DirectionIndex A (D.dir i) 2 → HasThreeHamiltonDecomp A S)
    (hgcd3 : ∀ (A : FinAbelianGroup) (S : SixRegCayley A),
      ZeroInv.CyclicGroup A →
      ∀ (D : ZeroInv.Directions A S) (i : Fin 3),
        SectionFour.DirectionIndex A (D.dir i) 3 → HasThreeHamiltonDecomp A S)
    (A : FinAbelianGroup) (S : SixRegCayley A)
    (hcyc : ZeroInv.CyclicGroup A) :
    HasThreeHamiltonDecomp A S :=
  FourSheet.finish B hgcd2 hgcd3 hcyc

open SectionFour in
theorem build_zero_inv_baselines_of_circulants (B : AlspachSixReg.ClassicalInvFreeBaselines)
    (hcirc : ∀ (A : FinAbelianGroup) (S : SixRegCayley A),
      ZeroInv.CyclicGroup A → HasThreeHamiltonDecomp A S) : ZeroInvBaselines where
  smallQuartic := B.smallQuarticFibre
  oddOrder A S ho := by
    refine B.wlk09 A S ?_ ho
    intro i hit
    let s := S.gens i
    have nz : s ≠ A.zero := S.gens_ne_zero i
    have ret : multiple A s 2 = A.zero := by simpa [multiple, A.zero_add, s] using hit
    have least (k : Nat) (w : 0 < k ∧ multiple A s k = A.zero) : 2 ≤ k := by
      by_cases e : k = 1
      · exact (nz (by simpa [e, multiple, A.zero_add] using w.2)).elim
      · omega
    have eq := FourSheet.countIndex (FourSheet.quotientIndex (A := A) s)
      (by decide : 0 < 2) ret least
    omega
  circulants := hcirc
  indexTwo A S D i h := B.westlund12 A S _ (FourSheet.triple D).free (D.named i)
    (h.1 ▸ FourSheet.quotientIndex (D.dir i)) h.2
  largeIndex A S D i he h := by
    apply B.westlund14 A S _ _ (FourSheet.triple D).free he (D.named i)
      (FourSheet.quotientIndex (D.dir i)) h.1
    intro u gen hp hn inside
    obtain ⟨j, e | e⟩ := ((FourSheet.triple D).support _).mp gen
    · change u = D.dir j at e
      rw [e] at inside
      exact h.2 j (fun t => hp (e.trans (congrArg D.dir t))) (FourSheet.member.mpr inside)
    · change u = A.neg (D.dir j) at e
      apply h.2 j (fun t => hn (e.trans (congrArg (fun k => A.neg (D.dir k)) t)))
      apply FourSheet.member.mpr
      simpa only [e, A.neg_add, A.neg_neg] using directionNeg inside
  doubledTriangle := section4_doubled_triangle B

end AlspachSixReg
