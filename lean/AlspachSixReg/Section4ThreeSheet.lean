import AlspachSixReg.SpecGate
import AlspachSixReg.TwistedBundle
import AlspachSixReg.NoncyclicZeroInv
import AlspachSixReg.CirculantsAndThreeSheet
import AlspachSixReg.ZeroInvClosure
import AlspachSixReg.Section4DoubledTriangle

/- The explicit switch and connectivity proofs make this module longer than the
   suggested range. Lean was not run. Elaboration and warning status are unverified. -/

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace AlspachSixReg
namespace ThreeSheet

open SectionFour
open ZeroInv (Walk Directions)
open ZeroInv.Closure (Factors initial directionEdge)

private abbrev Face {n : Nat} {adj : Fin n → Fin n → Prop} (F : Factors adj) :=
  ZeroInv.Closure.Square F

variable {A : FinAbelianGroup} {S : SixRegCayley A}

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

private noncomputable def idx (A : FinAbelianGroup) (s : Vertex A) :=
  (ZeroInv.quotient A s).B.order

private theorem indexSpec (A : FinAbelianGroup) (s : Vertex A) :
    DirectionIndex A s (idx A s) := by
  let Q := ZeroInv.quotient A s
  refine ⟨Q.proj, Q.onto, fun x y => (Q.same x y).trans ?_⟩
  exact ⟨fun ⟨z, h, e⟩ => ⟨z, member.mp h, e⟩,
    fun ⟨z, h, e⟩ => ⟨z, member.mpr h, e⟩⟩

private noncomputable def period (A : FinAbelianGroup) (s : Vertex A) :=
  Classical.choose (periodExists A s)

private theorem periodSpec (A : FinAbelianGroup) (s : Vertex A) :
    (0 < period A s ∧ multiple A s (period A s) = A.zero) ∧
    ∀ k, (0 < k ∧ multiple A s k = A.zero) → period A s ≤ k :=
  Classical.choose_spec (periodExists A s)

private theorem outside {a s : Vertex A} (h : idx A a = 3)
    (out : ¬ ZeroInv.CyclicMember A a s) (x : Vertex A) : PairSpan A a s x := by
  let Q := ZeroInv.quotient A a
  let B := Q.B
  let v := Q.proj s
  let next (y : Fin B.order) := B.add y v
  have fixed (y) : next y ≠ y := fun e =>
    out ((Q.kernel s).mpr (B.add_left_cancel (e.trans (B.add_zero y).symm)))
  have inj : Function.Injective next := fun {_ _} e => B.add_right_cancel e
  have orbit {n : Nat} (three : n = 3) (g : Fin n → Fin n)
      (no : ∀ y, g y ≠ y) (one : Function.Injective g) (y u : Fin n) :
      u = y ∨ u = g y ∨ u = g (g y) := by
    subst n
    have exhaust : ∀ a b c t : Fin 3, a ≠ b → b ≠ c → a ≠ c →
        t = a ∨ t = b ∨ t = c := by decide
    by_cases p : u = y
    · exact Or.inl p
    by_cases t : u = g y
    · exact Or.inr (Or.inl t)
    rcases exhaust y (g y) u (g (g y)) (no y).symm (Ne.symm t) (Ne.symm p) with e | e | e
    · rcases exhaust y (g y) u (g u) (no y).symm (Ne.symm t) (Ne.symm p) with k | k | k
      · exact False.elim (t (one (k.trans e.symm)))
      · exact False.elim (p (one k))
      · exact False.elim (no u k)
    · exact False.elim (no (g y) e)
    · exact Or.inr (Or.inr e.symm)
  have rep : ∃ n, Q.proj (multiple A s n) = Q.proj x := by
    rcases orbit h next fixed inj B.zero (Q.proj x) with e | e | e
    · exact ⟨0, Q.zero_eq.trans e.symm⟩
    · exact ⟨1, (congrArg Q.proj (A.zero_add s)).trans ((B.zero_add v).symm.trans e.symm)⟩
    · refine ⟨2, ?_⟩
      change Q.proj (A.add (A.add A.zero s) s) = Q.proj x
      rw [A.zero_add, Q.add_eq]
      exact (congrArg (fun w => B.add w v) (B.zero_add v).symm).trans e.symm
  obtain ⟨n, en⟩ := rep
  obtain ⟨z, hz, eq⟩ := (Q.same ..).mp en
  exact ⟨z, _, member.mp hz, directionMultiple (directionSelf A s) n,
    eq.symm.trans (A.add_comm ..)⟩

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

private theorem spanRev {a b : Vertex A} (ab : ∀ x, PairSpan A a b x) (x : Vertex A) :
    PairSpan A b a x := by
  obtain ⟨u, v, hu, hv, e⟩ := ab x
  exact ⟨v, u, hv, hu, e.trans (A.add_comm u v)⟩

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

/- After the first m links of a path, the common component has labels 0 through m.
   Truncated subtraction labels this component by zero and separates all others. -/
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
  · rw [ite_eq_left rfl, ite_eq_right q.different.symm, ite_eq_left rfl]; exact e
  · rw [ite_eq_right q.different.symm, ite_eq_left rfl]; exact e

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

private def line (a w : Vertex A) (t : Nat) := A.add w (multiple A a t)

private theorem lineNext (a w : Vertex A) (t : Nat) :
    A.add (line a w t) a = line a w (t + 1) := A.add_assoc ..

private theorem lineShift (a w s : Vertex A) (t : Nat) :
    A.add (line a w t) s = line a (A.add w s) t := rectangle A ..

private theorem lineIndex {a w : Vertex A} {m n : Nat} (hm : m < period A a)
    (hn : n < period A a) (e : line a w m = line a w n) : m = n :=
  congrArg Fin.val (@multipleInjective A a (period A a) (periodSpec A a).2
    ⟨m, hm⟩ ⟨n, hn⟩ (A.add_left_cancel e))

private theorem lineLabel (f : CharacterThree A) {a : Vertex A} (ha : f.val a = 0)
    (w : Vertex A) (t : Nat) : f.val (line a w t) = f.val w := by
  induction t with
  | zero => simp only [line, multiple, A.add_zero]
  | succ t ih => rw [← lineNext, f.add, ih, ha, Fin.add_zero]

private theorem sheets {a b c : Vertex A} (f : CharacterThree A) (fb : f.val b = 1)
    (fc : f.val c = 1) (same : ∀ x y, InSameCoset A a x y ↔ f.val x = f.val y)
    (x : Vertex A) : ∃ t, t < period A a ∧
      (x = line a A.zero t ∨ x = line a b t ∨ x = line a (A.add b c) t) := by
  have find (w) (eq : f.val w = f.val x) : ∃ t, t < period A a ∧ x = line a w t := by
    obtain ⟨u, hu, e⟩ := (same w x).mpr eq
    obtain ⟨t, g⟩ := (directionRepresentatives (periodSpec A a).1.1 (periodSpec A a).1.2 u).mp hu
    exact ⟨t.val, t.isLt, e.symm.trans (congrArg (A.add w) g)⟩
  rcases finThree (f.val x) with e | e | e
  · obtain ⟨t, ht, w⟩ := find A.zero (f.zero.trans e.symm)
    exact ⟨t, ht, Or.inl w⟩
  · obtain ⟨t, ht, w⟩ := find b (fb.trans e.symm)
    exact ⟨t, ht, Or.inr (Or.inl w)⟩
  · obtain ⟨t, ht, w⟩ := find (A.add b c) (by rw [f.add, fb, fc, e]; decide)
    exact ⟨t, ht, Or.inr (Or.inr w)⟩

private theorem sheetBound {q : Nat} {X Y Z : Nat → Vertex A}
    (cover : ∀ x, ∃ t, t < q ∧ (x = X t ∨ x = Y t ∨ x = Z t)) : A.order ≤ 3 * q := by
  let ts := List.range q
  let vs := ts.map X ++ (ts.map Y ++ ts.map Z)
  have all : List.finRange A.order ⊆ vs := by
    intro x _
    obtain ⟨t, ht, e | e | e⟩ := cover x
    all_goals rw [e]; simp only [vs, List.mem_append]
    · exact Or.inl (List.mem_map_of_mem (List.mem_range.mpr ht))
    · exact Or.inr (Or.inl (List.mem_map_of_mem (List.mem_range.mpr ht)))
    · exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_range.mpr ht)))
  have le := (List.nodup_finRange _).length_le_of_subset all
  simp only [vs, ts, List.length_finRange, List.length_append, List.length_map, List.length_range] at le
  omega

private def rank {s a : Vertex A} (C : CosetChart A s a) (w x : Vertex A) :=
  (C.label (A.add (A.neg w) x)).val

private theorem rankEq {s a : Vertex A} (C : CosetChart A s a) (w x y : Vertex A) :
    rank C w x = rank C w y ↔ InSameCoset A s x y :=
  (show (C.label (A.add (A.neg w) x)).val = (C.label (A.add (A.neg w) y)).val ↔
    C.label (A.add (A.neg w) x) = C.label (A.add (A.neg w) y) from
      ⟨Fin.ext, congrArg Fin.val⟩).trans ((C.same ..).trans (translateCoset ..))

private theorem rankLine {s a : Vertex A} (C : CosetChart A s a) (w : Vertex A) (t : Nat) :
    rank C w (line a w t) = t % C.size := by
  simp only [rank, line, ← A.add_assoc, A.add_left_neg, A.zero_add, C.scalar]

private theorem runBand (P : Triple A S) {p a : Fin 3} (ne : p ≠ a)
    (w s : Vertex A) (h : Nat) (wide : 2 * h ≤ period A (P.dir a))
    (f : CharacterThree A) (ha : f.val (P.dir a) = 0) (hp : f.val (P.dir p) = 1)
    (C : CosetChart A s (P.dir a)) (sz : C.size = h) (within : InDirection A s (P.dir p))
    (F : Factors (CayleyAdj A S.gens))
    (comp : ∀ x y, Walk (F.edge p) x y ↔ InSameCoset A s x y)
    (legal : ∀ r, r + 1 < h → ∀ d x, Hit P p a (line (P.dir a) w (threeSheetCut h r)) d x →
      Own P F d d x) :
    let z r := line (P.dir a) w (threeSheetCut h r)
    ∃ G : Factors (CayleyAdj A S.gens), (∀ x y, Walk (G.edge p) x y) ∧
      (∀ k, k ≠ p → k ≠ a → G.edge k = F.edge k) ∧
      (∀ k d x, (∀ r, r + 1 < h → ¬ Hit P p a (z r) d x) → (Own P G k d x ↔ Own P F k d x)) ∧
      (∀ r, r + 1 < h → ∀ d x, Hit P p a (z r) d x → Own P G (if d = p then a else p) d x) := by
  let z r := line (P.dir a) w (threeSheetCut h r)
  have ends (r : Nat) (hr : r < h - 1) :
      rank C w (z r) = r ∧ rank C w (step P p (step P a (z r))) = r + 1 := by
    have res := threeSheetResidue (h := h) (i := r) (by omega)
    refine ⟨(rankLine C w _).trans (by simpa only [sz] using res), ?_⟩
    have ins : InSameCoset A s (step P a (z r)) (step P p (step P a (z r))) :=
      ⟨P.dir p, within, rfl⟩
    rw [← (rankEq C w _ _).mpr ins]
    change rank C w (A.add (line (P.dir a) w (threeSheetCut h r)) (P.dir a)) = _
    rw [lineNext, rankLine, sz, Nat.add_mod, res,
      Nat.mod_eq_of_lt (by omega : 1 < h), Nat.mod_eq_of_lt (by omega : r + 1 < h)]
  have uniq (r : Nat) (hr : r < h - 1) (u : Nat) (hu : u < h - 1) (d x)
      (t : Hit P p a (z r) d x) (v : Hit P p a (z u) d x) : r = u := by
    have gr := threeSheetGaps (i := r) (j := u) (by omega) (by omega) wide
    have gu := threeSheetGaps (i := u) (j := r) (by omega) (by omega) wide
    have same : z r = z u → r = u := fun e =>
      (ends r hr).1.symm.trans ((congrArg (rank C w) e).trans (ends u hu).1)
    have gap₁ : step P a (z r) ≠ z u := fun e => gr.2
      (lineIndex gr.1 (Nat.lt_trans (Nat.lt_succ_self _) gu.1)
        ((lineNext (P.dir a) w (threeSheetCut h r)).symm.trans e))
    have gap₂ : step P a (z u) ≠ z r := fun e => gu.2
      (lineIndex gu.1 (Nat.lt_trans (Nat.lt_succ_self _) gr.1)
        ((lineNext (P.dir a) w (threeSheetCut h u)).symm.trans e))
    have sep (v t : Nat) : z v ≠ step P p (z t) := by
      have left (m) : f.val (z m) = f.val w := lineLabel f ha w _
      have right : f.val (step P p (z t)) = f.val w + 1 :=
        (f.add (z t) (P.dir p)).trans (by rw [left t, hp])
      exact fun e => (by decide : ∀ i : Fin 3, i ≠ i + 1) _
        ((left v).symm.trans ((congrArg f.val e).trans right))
    have sa : step P a (z r) = step P a (z u) → r = u := fun e => same (A.add_right_cancel e)
    have sp : step P p (z r) = step P p (z u) → r = u := fun e => same (A.add_right_cancel e)
    have hru := sep r u
    have hur := sep u r
    unfold Hit at t v
    grind (splits := 32) only
  obtain ⟨G, joined, other, keep, put⟩ := strip P F ne z (rank C w) (h - 1)
    (fun x y => (comp x y).trans (rankEq C w x y).symm) ends
    (fun r hr => legal r (by omega)) uniq
  refine ⟨G, ?_, other, fun k d x e => keep k d x (fun r hr => e r (by omega)),
    fun r hr => put r (by omega)⟩
  intro x y
  apply (joined x y).mpr
  have bound (v : Vertex A) : rank C w v < h :=
    Nat.lt_of_lt_of_le (C.label (A.add (A.neg w) v)).isLt (Nat.le_of_eq sz)
  have bx := bound x
  have by' := bound y
  omega

private theorem still {s a u : Vertex A} (C : CosetChart A s a)
    (hu : InDirection A s u) (x : Vertex A) : C.label (A.add x u) = C.label x :=
  ((C.same x _).mpr ⟨u, hu, rfl⟩).symm

private theorem includeCoset {b c x y : Vertex A} (hc : InDirection A b c)
    (hx : InSameCoset A c x y) : InSameCoset A b x y := by
  obtain ⟨v, h, e⟩ := hx
  exact ⟨v, directionTrans hc h, e⟩

private theorem halves {a b c : Vertex A} {h : Nat} (_hh : 0 < h)
    (B : CosetChart A b a) (C : CosetChart A c a) (bs : B.size = h) (cs : C.size = 2 * h)
    (sub : InDirection A b c) (z x : Vertex A) (e : B.label x = B.label z) :
    InSameCoset A c z x ∨ InSameCoset A c (A.add (A.add z c) b) x := by
  have reduce (v : Vertex A) : (B.label v).val = (C.label v).val % h := by
    let t := (C.label v).val
    have eq : C.label v = C.label (multiple A a t) :=
      Fin.ext ((C.scalar t).trans (Nat.mod_eq_of_lt (C.label v).isLt)).symm
    exact (congrArg Fin.val ((B.same ..).mpr (includeCoset sub ((C.same ..).mp eq)))).trans
      ((B.scalar t).trans (congrArg (fun n => t % n) bs))
  have nonzero : (C.label b).val ≠ 0 := by
    intro eq
    have inside := cosetZero.mp ((C.same A.zero b).mp (Fin.ext (C.atZero.trans eq.symm)))
    have both : DirectionIndex A b C.size := ⟨C.label, C.onto, fun u v =>
      (C.same u v).trans ⟨includeCoset sub, includeCoset inside⟩⟩
    have bad := indexUnique B.index both
    omega
  have bound (v : Vertex A) : (C.label v).val < 2 * h :=
    Nat.lt_of_lt_of_le (C.label v).isLt (Nat.le_of_eq cs)
  have delta : (C.label b).val = h := by
    have ef := reduce b
    rw [B.atDir, modInTwoPeriods (bound b)] at ef
    split at ef <;> omega
  by_cases same : C.label z = C.label x
  · exact Or.inl ((C.same ..).mp same)
  apply Or.inr
  apply (C.same ..).mp
  apply Fin.ext
  rw [C.plus, still C (directionSelf A c), delta]
  refine (congrArg (fun n => ((C.label z).val + h) % n) cs).trans ?_
  have diff : (C.label z).val ≠ (C.label x).val := fun t => same (Fin.ext t)
  have ex := (reduce x).symm.trans ((congrArg Fin.val e).trans (reduce z))
  have bz := bound z
  have bx := bound x
  rw [modInTwoPeriods bx, modInTwoPeriods bz] at ex
  rw [modInTwoPeriods (h := 2 * h) (by omega : (C.label z).val + h < 2 * (2 * h))]
  split <;> split at ex <;> (try split at ex) <;> omega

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

private theorem doubleBase (P : Triple A S) {j k : Fin 3} (jk : j ≠ k)
    (a : Vertex A) (B : CosetChart A (P.dir j) a) (C : CosetChart A (P.dir k) a)
    {h : Nat} (hh : 0 < h) (bs : B.size = h) (cs : C.size = 2 * h)
    (sub : InDirection A (P.dir j) (P.dir k))
    (z : Fin B.size → Vertex A) (loc : ∀ t, B.label (z t) = t) :
    ∃ F : Factors (CayleyAdj A S.gens),
      (∀ x y, Walk (F.edge j) x y ↔ InSameCoset A (P.dir j) x y) ∧
      (∀ x y, Walk (F.edge k) x y ↔ InSameCoset A (P.dir j) x y) ∧
      (∀ d x, (¬ Hit P j k (z (B.label x)) d x) → Own P F d d x) := by
  let I := initial (dirs P)
  let ok (t : Fin B.size) (d x) (_ : Hit P j k (z t) d x) : Own P I d d x := Or.inl rfl
  let Q t := face P I jk (z t) (ok t)
  have corners (t) : B.label (Q t).a = t ∧ B.label (Q t).b = t ∧
      B.label (Q t).c = t ∧ B.label (Q t).d = t := by
    dsimp only [Q, face, step]
    simp only [still B (directionSelf A (P.dir j)), still B sub, loc, and_self]
  let F := ZeroInv.Closure.switchLayers B.label Q corners
  have b (t) := localFace P (Q t) B.label rfl rfl
    (fun {_ _} h => (B.same ..).mpr h) ((loc t).trans (corners t).2.2.1.symm)
    (fun _ eq => Or.inl ((B.same ..).mp eq.symm))
  have c (t) := localFace P (turned (Q t)) B.label rfl (rectangle A ..)
    (fun {_ _} h => (B.same ..).mpr (includeCoset sub h)) ((loc t).trans (corners t).2.2.1.symm)
    (fun x eq => halves hh B C bs cs sub (z t) x eq)
  refine ⟨F, ?_, ?_, ?_⟩
  · exact fun x y => (byLayer B.label (fun t => (Q t).flip.edge j) (fun t => (b t).1)
      (fun t x y u v => (b t).2 x y (u.trans (loc t).symm) (v.trans (loc t).symm))
      x y).trans (B.same x y)
  · have per (t : Fin B.size) : (Q t).flip.edge k = (turned (Q t)).flip.edge k := turnedEq (Q t)
    exact fun x y => (byLayer B.label (fun t => (Q t).flip.edge k)
      (fun t => by rw [per t]; exact (c t).1)
      (fun t x y u v => by
        rw [per t]
        exact (c t).2 x y (u.trans (loc t).symm) (v.trans (loc t).symm))
      x y).trans (B.same x y)
  · intro d x free
    let t := B.label x
    exact ((Q t).offBorder (fun e => free ((rim P I jk (z t) (ok t) d x).mp e))).mpr
      (Or.inl rfl)

/- X and Y meet at both ends of every first-family cut. Walking backwards
   from the next such meeting connects matching columns. These connections
   replace every missing edge on Z by a walk through X and Y. -/
private theorem rails {V : Type} {E : V → V → Prop} {q : Nat} (pos : 0 < q)
    (X Y Z : Nat → V) (K L : Nat → Prop) (wrap : X q = X 0 ∧ Y q = Y 0)
    (cover : ∀ v, ∃ t, t < q ∧ (v = X t ∨ v = Y t ∨ v = Z t))
    (first : K 0) (gap : ∀ t, t < q → L t → ¬ K t)
    (next : ∀ t, t < q → K t → t + 1 < q ∧ L (t + 1))
    (xy : ∀ t, t < q → K t ∨ L t → Walk E (X t) (Y t))
    (yz : ∀ t, t < q → L t → Walk E (Y t) (Z t) ∧ Walk E (Y (t + 1)) (Z (t + 1)))
    (xx : ∀ t, t < q → ¬ K t → E (X t) (X (t + 1)))
    (yy : ∀ t, t < q → ¬ K t → ¬ L t → E (Y t) (Y (t + 1)))
    (zz : ∀ t, t < q → ¬ L t → E (Z t) (Z (t + 1))) (x y : V) : Walk E x y := by
  have mates (t : Nat) (ht : t ≤ q) : Walk E (X t) (Y t) := by
    have go (d : Nat) (hd : d ≤ q) : Walk E (X (q - d)) (Y (q - d)) := by
      induction d with
      | zero => simpa only [Nat.sub_zero, wrap.1, wrap.2] using xy 0 pos (Or.inl first)
      | succ d ih =>
        let n := q - (d + 1)
        have hn : n < q := by dsimp [n]; omega
        by_cases cut : K n ∨ L n
        · exact xy n hn cut
        · have k : ¬ K n := fun e => cut (Or.inl e)
          have l : ¬ L n := fun e => cut (Or.inr e)
          have w := ih (by omega : d ≤ q)
          have eq : q - d = n + 1 := by dsimp [n]; omega
          rw [eq] at w
          exact .join (.edge (xx n hn k)) (.join w (.back (.edge (yy n hn k l))))
    simpa only [Nat.sub_sub_self ht] using go (q - t) (Nat.sub_le ..)
  have spine (t : Nat) (ht : t ≤ q) : Walk E (Z 0) (Z t) := by
    induction t with
    | zero => exact .stay _
    | succ t ih =>
      have h : t < q := by omega
      apply Walk.join (ih (by omega))
      by_cases cut : L t
      · obtain ⟨left, right⟩ := yz t h cut
        exact .join (.back left) (.join (.back (mates t (by omega)))
          (.join (.edge (xx t h (gap t h cut))) (.join (mates (t + 1) ht) right)))
      · exact .edge (zz t h cut)
  have atCut {t : Nat} (h : t < q) (cut : K t) : Walk E (Z 0) (X (t + 1)) := by
    obtain ⟨bound, following⟩ := next t h cut
    exact .join (spine (t + 1) (by omega)) (.join (.back (yz _ bound following).1)
      (.back (mates (t + 1) (by omega))))
  have fromOne (t : Nat) (ht : t < q) : Walk E (Z 0) (X (t + 1)) := by
    induction t with
    | zero => exact atCut pos first
    | succ t ih =>
      by_cases cut : K (t + 1)
      · exact atCut ht cut
      · exact .join (ih (by omega)) (.edge (xx _ ht cut))
  have outer (t : Nat) (ht : t < q) : Walk E (Z 0) (X t) := by
    cases t with
    | zero =>
      have w := fromOne (q - 1) (by omega)
      simpa only [show q - 1 + 1 = q by omega, wrap.1] using w
    | succ t => exact fromOne t (by omega)
  have reach (v : V) : Walk E (Z 0) v := by
    obtain ⟨t, h, e | e | e⟩ := cover v
    · exact e.symm ▸ outer t h
    · exact e.symm ▸ Walk.join (outer t h) (mates t (by omega))
    · exact e.symm ▸ spine t (by omega)
  exact .join (.back (reach x)) (reach y)

private theorem assemble (P : Triple A S) (i j k : Fin 3) (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k)
    (f : CharacterThree A) (fa : f.val (P.dir i) = 0) (fb : f.val (P.dir j) = 1)
    (fc : f.val (P.dir k) = 1) (same : ∀ x y, InSameCoset A (P.dir i) x y ↔ f.val x = f.val y)
    {h : Nat} (hh : 3 ≤ h) (wide : 2 * h ≤ period A (P.dir i))
    (B : CosetChart A (P.dir j) (P.dir i)) (bs : B.size = h)
    {s : Vertex A} (C : CosetChart A s (P.dir i)) (cs : C.size = h) (sub : InDirection A s (P.dir k))
    (F : Factors (CayleyAdj A S.gens))
    (cb : ∀ x y, Walk (F.edge j) x y ↔ InSameCoset A (P.dir j) x y)
    (cc : ∀ x y, Walk (F.edge k) x y ↔ InSameCoset A s x y)
    (ea : ∀ x, Own P F i i x) (eb : ∀ t, Own P F j j (line (P.dir i) A.zero t))
    (ec : ∀ t, 0 < t → t ≤ 2 * h → Own P F k k (line (P.dir i) (P.dir j) t)) :
    HasThreeHamiltonDecomp A S := by
  let a := P.dir i
  let b := P.dir j
  let c := P.dir k
  let q := period A a
  let T := threeSheetCut h
  let X := line a A.zero
  let Y := line a b
  let Z := line a (A.add b c)
  have xi (t) : step P i (X t) = X (t + 1) := lineNext ..
  have yi (t) : step P i (Y t) = Y (t + 1) := lineNext ..
  have zi (t) : step P i (Z t) = Z (t + 1) := lineNext ..
  have xb (t) : step P j (X t) = Y t :=
    (lineShift a A.zero b t).trans (congrArg (fun w => line a w t) (A.zero_add b))
  have yc (t) : step P k (Y t) = Z t := lineShift ..
  have ys (t) : line a (A.add b a) t = Y (t + 1) := (lineShift a b a t).symm.trans (yi t)
  have gap {r u : Nat} (hr : r + 1 < h) (hu : u + 1 < h) :
      T r + 1 < q ∧ T r + 1 ≠ T u := threeSheetGaps hr hu wide
  have up {r : Nat} (hr : r + 1 < h) : T r + 2 ≤ 2 * h := by
    dsimp [T, threeSheetCut]; split <;> omega
  have one (t) : f.val (X t) = 0 := (lineLabel f fa _ _).trans f.zero
  have two (t) : f.val (Y t) = 1 := (lineLabel f fa _ _).trans fb
  have three (t) : f.val (Z t) = 2 :=
    (lineLabel f fa _ _).trans (by rw [f.add, fb, fc]; decide)
  have xyN (r u) : X r ≠ Y u := fun e => (by decide : (0 : Fin 3) ≠ 1)
    ((one r).symm.trans ((congrArg f.val e).trans (two u)))
  have xzN (r u) : X r ≠ Z u := fun e => (by decide : (0 : Fin 3) ≠ 2)
    ((one r).symm.trans ((congrArg f.val e).trans (three u)))
  have yzN (r u) : Y r ≠ Z u := fun e => (by decide : (1 : Fin 3) ≠ 2)
    ((two r).symm.trans ((congrArg f.val e).trans (three u)))
  have HB (r d x) : Hit P j i (X (T r)) d x ↔
      (d = j ∧ (x = X (T r) ∨ x = X (T r + 1))) ∨
      (d = i ∧ (x = X (T r) ∨ x = Y (T r))) := by simp only [Hit, xi, xb]
  let v r := line a (A.add b a) (T r)
  have HC (r d x) : Hit P k i (v r) d x ↔
      (d = k ∧ (x = Y (T r + 1) ∨ x = Y (T r + 2))) ∨
      (d = i ∧ (x = Y (T r + 1) ∨ x = Z (T r + 1))) := by simp only [Hit, v, ys, yi, yc]
  obtain ⟨G, bj, gOther, gKeep, gPut⟩ := runBand P ji A.zero b h wide f fa fb B bs
    (directionSelf A b) F cb (by
      intro r _ d x hit
      rcases (HB r d x).mp hit with ⟨rfl, hx | hx⟩ | ⟨rfl, _⟩
      · rw [hx]; exact eb _
      · rw [hx]; exact eb _
      · exact ea _)
  have clear {r u d x} (hr : r + 1 < h) (hu : u + 1 < h) (vhit : Hit P k i (v u) d x) :
      ¬ Hit P j i (X (T r)) d x := by
    intro bhit
    have bside := (HB ..).mp bhit
    have cside := (HC ..).mp vhit
    have g₁ := gap hr hu
    have g₂ := gap hu hr
    have off : Y (T r) ≠ Y (T u + 1) := fun e =>
      g₂.2 (lineIndex g₂.1 (Nat.lt_trans (Nat.lt_succ_self _) g₁.1) e.symm)
    have e₁ := xyN (T r) (T u + 1)
    have e₂ := xzN (T r) (T u + 1)
    have e₃ := yzN (T r) (T u + 1)
    grind (splits := 32) only
  have cG : ∀ x y, Walk (G.edge k) x y ↔ InSameCoset A s x y := by
    rw [gOther k jk.symm ki]
    exact cc
  obtain ⟨H, ck, other, hKeep, hPut⟩ := runBand P ki (A.add b a) s h wide f fa fc C cs sub G cG
    (by
      intro r hr d x hit
      apply (gKeep d d x (fun u hu => clear hu hr hit)).mpr
      rcases (HC r d x).mp hit with ⟨rfl, e | e⟩ | ⟨rfl, _⟩
      · rw [e]; exact ec _ (by omega) (by have := up hr; omega)
      · rw [e]; exact ec _ (by omega) (up hr)
      · exact ea x)
  let E := H.edge i
  have bridgeB {r x} (hr : r + 1 < h) (e : x = X (T r) ∨ x = X (T r + 1)) :
      E x (step P j x) := by
    apply (hKeep i j x (fun u _ t => Or.elim ((HC u j x).mp t)
      (fun z => jk z.1) (fun z => ji z.1))).mpr
    have hput := gPut r hr j x ((HB ..).mpr (Or.inl ⟨rfl, e⟩))
    rw [ite_eq_left rfl] at hput
    exact hput
  have bridgeC {r x} (hr : r + 1 < h) (e : x = Y (T r + 1) ∨ x = Y (T r + 2)) :
      E x (step P k x) := by
    have hput := hPut r hr k x ((HC ..).mpr (Or.inl ⟨rfl, e⟩))
    rw [ite_eq_left rfl] at hput
    exact hput
  have straight (x) (bFree : ∀ r, r + 1 < h → x ≠ X (T r) ∧ x ≠ Y (T r))
      (cFree : ∀ r, r + 1 < h → x ≠ Y (T r + 1) ∧ x ≠ Z (T r + 1)) : E x (step P i x) := by
    have notC r (hr : r + 1 < h) : ¬ Hit P k i (v r) i x := by
      intro e
      obtain ⟨u, w⟩ := cFree r hr
      have := (HC ..).mp e
      grind (splits := 32) only
    have notB r (hr : r + 1 < h) : ¬ Hit P j i (X (T r)) i x := by
      intro e
      obtain ⟨u, w⟩ := bFree r hr
      have := (HB ..).mp e
      grind (splits := 32) only
    exact (hKeep i i x notC).mpr ((gKeep i i x notB).mpr (ea x))
  let K t := ∃ r, r + 1 < h ∧ t = T r
  let L t := ∃ r, r + 1 < h ∧ t = T r + 1
  have noK (w : Vertex A) {t r : Nat} (ht : t < q) (hr : r + 1 < h) (no : ¬ K t) :
      line a w t ≠ line a w (T r) := fun e =>
    no ⟨r, hr, lineIndex ht (Nat.lt_trans (Nat.lt_succ_self _) (gap hr hr).1) e⟩
  have noL (w : Vertex A) {t r : Nat} (ht : t < q) (hr : r + 1 < h) (no : ¬ L t) :
      line a w t ≠ line a w (T r + 1) := fun e => no ⟨r, hr, lineIndex ht (gap hr hr).1 e⟩
  have axis (x y : Vertex A) : Walk E x y := by
    have endLine (w : Vertex A) : line a w q = line a w 0 :=
      congrArg (A.add w) (periodSpec A a).1.2
    refine rails (periodSpec A a).1.1 X Y Z K L ⟨endLine _, endLine _⟩ (sheets f fb fc same)
      ⟨0, by omega, rfl⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x y
    · rintro t _ ⟨r, hr, rfl⟩ ⟨u, hu, e⟩
      exact (gap hr hu).2 e
    · rintro t _ ⟨r, hr, rfl⟩
      exact ⟨(gap hr hr).1, r, hr, rfl⟩
    · rintro t _ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;> apply Walk.edge <;> rw [← xb]
      · exact bridgeB hr (Or.inl rfl)
      · exact bridgeB hr (Or.inr rfl)
    · rintro t _ ⟨r, hr, rfl⟩
      constructor <;> apply Walk.edge <;> rw [← yc]
      · exact bridgeC hr (Or.inl rfl)
      · exact bridgeC hr (Or.inr rfl)
    · intro t ht nk
      rw [← xi]
      exact straight _ (fun r hr => ⟨noK _ ht hr nk, xyN _ _⟩) (fun _ _ => ⟨xyN _ _, xzN _ _⟩)
    · intro t ht nk nl
      rw [← yi]
      exact straight _ (fun r hr => ⟨(xyN _ _).symm, noK _ ht hr nk⟩)
        (fun r hr => ⟨noL _ ht hr nl, yzN _ _⟩)
    · intro t ht nl
      rw [← zi]
      exact straight _ (fun _ _ => ⟨(xzN _ _).symm, (yzN _ _).symm⟩)
        (fun r hr => ⟨(yzN _ _).symm, noL _ ht hr nl⟩)
  apply H.toDecomp A.order_pos
  intro l x y
  have all : l = i ∨ l = j ∨ l = k := by
    have ex : ∀ a b c t : Fin 3, b ≠ a → c ≠ a → b ≠ c → t = a ∨ t = b ∨ t = c := by decide
    exact ex i j k l ji ki jk
  rcases all with rfl | rfl | rfl
  · exact axis x y
  · rw [other _ jk ji]
    exact bj x y
  · exact ck x y

private theorem oriented (P : Triple A S) (i j k : Fin 3) (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k)
    (f : CharacterThree A) (fa : f.val (P.dir i) = 0) (fb : f.val (P.dir j) = 1)
    (fc : f.val (P.dir k) = 1) (same : ∀ x y, InSameCoset A (P.dir i) x y ↔ f.val x = f.val y)
    (ix : idx A (P.dir i) = 3) {h : Nat} (ib : DirectionIndex A (P.dir j) h)
    (hh : 3 ≤ h) (wide : 2 * h ≤ A.order / 3)
    (cases' : DirectionIndex A (P.dir k) h ∨ (DirectionIndex A (P.dir k) (2 * h) ∧
      InDirection A (P.dir j) (P.dir k) ∧ 8 < A.order / h)) : HasThreeHamiltonDecomp A S := by
  let a := P.dir i
  let b := P.dir j
  let c := P.dir k
  have span {v : Vertex A} (one : f.val v = 1) : ∀ x, PairSpan A v a x := by
    have miss : ¬ ZeroInv.CyclicMember A a v := by
      intro hv
      have e := (same A.zero v).mp (cosetZero.mpr (member.mp hv))
      exact (by decide : (0 : Fin 3) ≠ 1) (f.zero.symm.trans (e.trans one))
    exact spanRev (outside ix miss)
  obtain ⟨B⟩ := cosetChartExists A b a (span fb)
  obtain ⟨C⟩ := cosetChartExists A c a (span fc)
  have bs := indexUnique B.index ib
  have length : A.order ≤ 3 * period A a := sheetBound (A := A) (sheets f fb fc same)
  have w : 2 * h ≤ period A a := by omega
  rcases cases' with hc | ⟨hc, sub, big⟩
  · exact assemble P i j k ji ki jk f fa fb fc same hh w B bs C (indexUnique C.index hc)
      (directionSelf A c) (initial (dirs P)) (orbitWalk b) (orbitWalk c)
      (fun _ => Or.inl rfl) (fun _ => Or.inl rfl) (fun _ _ _ => Or.inl rfl)
  have three : 3 * h ≤ period A a := by
    have le : 9 * h ≤ A.order := (Nat.le_div_iff_mul_le (by omega : 0 < h)).mp big
    omega
  /- On sheet 1 the reserved c-tails have columns from 1 through 2h.
     Column 0 and the columns 2h+t for 0<t<h give one free origin per b-coset. -/
  let atCol (t : Fin B.size) := if t.val = 0 then 0 else 2 * h + t.val
  let z (t : Fin B.size) := line a b (atCol t)
  have loc (t) : B.label (z t) = t := by
    apply Fin.ext
    change (B.label (A.add b (multiple A a (atCol t)))).val = t.val
    rw [B.plus, B.atDir, B.scalar, Nat.zero_add, Nat.mod_mod]
    refine (congrArg (fun n => atCol t % n) bs).trans ?_
    have ht : t.val < h := Nat.lt_of_lt_of_le t.isLt (Nat.le_of_eq bs)
    unfold atCol
    split <;> rename_i e
    · simp [e]
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht]
  obtain ⟨F, bj, ck, free⟩ := doubleBase P jk a B C (by omega) bs (indexUnique C.index hc) sub z loc
  apply assemble P i j k ji ki jk f fa fb fc same hh w B bs B bs sub F bj ck
  · intro x
    apply free
    exact fun t => Or.elim t (fun e => ji e.1.symm) (fun e => ki e.1.symm)
  · intro n
    let x := line a A.zero n
    let t := B.label x
    have lx : f.val x = 0 := (lineLabel f fa _ _).trans f.zero
    have lz : f.val (z t) = 1 := (lineLabel f fa _ _).trans fb
    have lc : f.val (step P k (z t)) = 2 := (f.add (z t) c).trans (by rw [lz, fc]; decide)
    apply free
    change ¬ Hit P j k (z t) j x
    rintro (⟨_, e | e⟩ | ⟨bad, _⟩)
    · exact (by decide : (0 : Fin 3) ≠ 1) (lx.symm.trans ((congrArg f.val e).trans lz))
    · exact (by decide : (0 : Fin 3) ≠ 2) (lx.symm.trans ((congrArg f.val e).trans lc))
    · exact jk bad
  · intro n hn hn'
    let x := line a b n
    let t := B.label x
    have ht : t.val < h := Nat.lt_of_lt_of_le t.isLt (Nat.le_of_eq bs)
    have bound : atCol t < period A a := by dsimp [atCol]; split <;> omega
    have lx : f.val x = 1 := (lineLabel f fa _ _).trans fb
    have lz : f.val (z t) = 1 := (lineLabel f fa _ _).trans fb
    have lb : f.val (step P j (z t)) = 2 := (f.add (z t) b).trans (by rw [lz, fb]; decide)
    apply free
    change ¬ Hit P j k (z t) k x
    rintro (⟨bad, _⟩ | ⟨_, e | e⟩)
    · exact jk bad.symm
    · have eq : n = atCol t := lineIndex (by omega) bound e
      dsimp [atCol] at eq
      split at eq <;> omega
    · exact (by decide : (1 : Fin 3) ≠ 2) (lx.symm.trans ((congrArg f.val e).trans lb))

end ThreeSheet

open SectionFour
open ThreeSheet in
/-- Three-sheet switching for equal indices and for nested subgroups of relative index two. -/
theorem lemma_three_sheet_switching
    (A : FinAbelianGroup) (S : SixRegCayley A) (D : ZeroInv.Directions A S)
    (i j k : Fin 3) (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k)
    (hdt : ZeroInv.DoubledTriangle D i)
    (h : Nat) (hb : SectionFour.DirectionIndex A (D.dir j) h)
    (hh : 3 ≤ h) (h2h : 2 * h ≤ A.order / 3)
    (hcase : SectionFour.DirectionIndex A (D.dir k) h ∨
      (SectionFour.DirectionIndex A (D.dir k) (2 * h) ∧
       SectionFour.InDirection A (D.dir j) (D.dir k) ∧
       8 < A.order / h)) :
    HasThreeHamiltonDecomp A S := by
  have ix : idx A (D.dir i) = 3 := hdt.1
  obtain ⟨f, fa, fb, same⟩ := CharacterThree.chart (outside ix (hdt.2 j hji))
    ((congrArg (DirectionIndex A (D.dir i)) ix).mp (indexSpec A (D.dir i)))
  have nz : f.val (D.dir k) ≠ 0 := fun e => hdt.2 k hki (member.mpr
    (cosetZero.mp ((same A.zero _).mpr (f.zero.trans e.symm))))
  obtain ⟨u, one⟩ : ∃ u : Bool, f.val (signed (A := A) u (D.dir k)) = 1 := by
    rcases finThree (f.val (D.dir k)) with e | e | e
    · exact False.elim (nz e)
    · exact ⟨false, e⟩
    · exact ⟨true, by change f.val (A.neg (D.dir k)) = 1; rw [f.neg, e]; decide⟩
  let sign (l : Fin 3) := if l = k then u else false
  let P := (triple D).resign sign
  have ai : P.dir i = D.dir i := by
    change signed (A := A) (if i = k then u else false) (D.dir i) = _
    rw [ite_eq_right hki.symm]; rfl
  have bj : P.dir j = D.dir j := by
    change signed (A := A) (if j = k then u else false) (D.dir j) = _
    rw [ite_eq_right hjk]; rfl
  have ck : P.dir k = signed (A := A) u (D.dir k) := by
    change signed (A := A) (if k = k then u else false) (D.dir k) = _
    rw [ite_eq_left rfl]
  have ind {m} (hc : DirectionIndex A (D.dir k) m) : DirectionIndex A (P.dir k) m := by
    obtain ⟨lab, onto, kernel⟩ := hc
    rw [ck]
    exact ⟨lab, onto, fun x y => (kernel x y).trans (sameSigned u (D.dir k) x y).symm⟩
  apply oriented P i j k hji hki hjk f
    (by simpa only [ai] using fa) (by simpa only [bj] using fb) (by simpa only [ck] using one)
    (by simpa only [ai] using same) (by simpa only [ai] using ix)
    (by simpa only [bj] using hb) hh h2h
  rcases hcase with hc | ⟨hc, sub, large⟩
  · exact Or.inl (ind hc)
  · refine Or.inr ⟨ind hc, ?_, large⟩
    rw [bj, ck]
    cases u with
    | false => exact sub
    | true => exact directionNeg sub

/-- A doubled-triangle quotient has a Hamilton decomposition. -/
theorem section4_doubled_triangle (B : ClassicalInvFreeBaselines)
    (A : FinAbelianGroup) (S : SixRegCayley A)
    (D : ZeroInv.Directions A S) (i : Fin 3)
    (hdt : ZeroInv.DoubledTriangle D i) :
    HasThreeHamiltonDecomp A S := by
  rcases section4_doubled_triangle_reduction B A S D i hdt with
    doneH | ⟨_, j, k, h, ji, ki, jk, hb, hh, wide, cases'⟩
  · exact doneH
  · exact lemma_three_sheet_switching A S D i j k ji ki jk hdt h hb hh wide cases'

end AlspachSixReg
