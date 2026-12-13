import AlspachSixReg.SpecGate
import AlspachSixReg.TwistedBundle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-!
Partial formalization, supplied inline. This module gives the baseline record,
the residual-quotient argument, the component calculation for an open strip,
the three-cap return, the coherent finish on a Hamilton word, and several
placement lemmas, including all three odd-layer choices.

The outstanding obligations are the subgroup and layer reductions for the
individual cases and the assembly of the switched factors into a
`SimpleThreeDecomp`. Consequently `theorem_zero_involutions` is still missing.
This source has not been elaborated with Lean.
-/

namespace AlspachSixReg
namespace ZeroInv

local instance (A : FinAbelianGroup) : Std.Associative A.add := ⟨A.add_assoc⟩
local instance (A : FinAbelianGroup) : Std.Commutative A.add := ⟨A.add_comm⟩

inductive CyclicMember (A : FinAbelianGroup) (s : Fin A.order) :
    Fin A.order → Prop where
  | zero : CyclicMember A s A.zero
  | generator : CyclicMember A s s
  | plus {x y : Fin A.order} :
      CyclicMember A s x → CyclicMember A s y → CyclicMember A s (A.add x y)
  | minus {x : Fin A.order} :
      CyclicMember A s x → CyclicMember A s (A.neg x)

def CyclicGroup (A : FinAbelianGroup) : Prop :=
  ∃ s : Fin A.order, ∀ x : Fin A.order, CyclicMember A s x

structure Directions (A : FinAbelianGroup) (S : SixRegCayley A) where
  dir : Fin 3 → Fin A.order
  named : ∀ i, ∃ r : Fin 6, S.gens r = dir i
  distinct : ∀ i j, i ≠ j → dir i ≠ dir j ∧ dir i ≠ A.neg (dir j)
  free : ∀ i, ¬ A.IsInvolution (dir i)
  cover : ∀ r : Fin 6, ∃ i : Fin 3,
    S.gens r = dir i ∨ S.gens r = A.neg (dir i)

private def row3 {T : Type} (a b c : T) (i : Fin 3) : T :=
  match i.val with
  | 0 => a
  | 1 => b
  | _ => c

private def row4 {T : Type} (a b c d : T) (i : Fin 4) : T :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private def row6 {T : Type} (a b c d e f : T) (i : Fin 6) : T :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

private theorem twoCases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

private theorem threeCases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private theorem fourCases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  decide

private theorem sixCases :
    ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  decide

private abbrev Representatives (p : Fin 6 → Fin 6) (v : Fin 3 → Fin 6) : Prop :=
  (∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ p (v j)) ∧
  ∀ k, ∃ i, k = v i ∨ k = p (v i)

private theorem pairingTable :
    ∀ a b c d e f : Fin 6,
      let p := row6 a b c d e f
      (∀ i, p (p i) = i ∧ p i ≠ i) →
      ∃ j k : Fin 6, Representatives p (row3 0 j k) := by
  intro a b c d e f p hp
  have hj_ex : ∃ j : Fin 6, j ≠ 0 ∧ j ≠ p 0 := by
    have h6 : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := sixCases
    rcases h6 (p 0) with h | h | h | h | h | h
    · exact False.elim ((hp 0).2 h)
    · exact ⟨2, by decide, by rw [h]; decide⟩
    · exact ⟨1, by decide, by rw [h]; decide⟩
    · exact ⟨1, by decide, by rw [h]; decide⟩
    · exact ⟨1, by decide, by rw [h]; decide⟩
    · exact ⟨1, by decide, by rw [h]; decide⟩
  obtain ⟨j, hj0, hjp0⟩ := hj_ex
  have hpj0 : p j ≠ 0 := fun h => hjp0 (by rw [← h, (hp j).1])
  have hpjp0 : p j ≠ p 0 := fun h => hj0 (by rw [← (hp j).1, h, (hp 0).1])
  have h4ne : ∀ u v w : Fin 6, ∃ k : Fin 6, k ≠ 0 ∧ k ≠ u ∧ k ≠ v ∧ k ≠ w := by decide
  obtain ⟨k, hk0, hkp0, hkj, hkpj⟩ := h4ne (p 0) j (p j)
  have hpk0 : p k ≠ 0 := fun h => hkp0 (by rw [← h, (hp k).1])
  have hpkp0 : p k ≠ p 0 := fun h => hk0 (by rw [← (hp k).1, h, (hp 0).1])
  have hpkj : p k ≠ j := fun h => hkpj (by rw [← h, (hp k).1])
  have hpkpj : p k ≠ p j := fun h => hkj (by rw [← (hp k).1, h, (hp j).1])
  refine ⟨j, k, ?_, ?_⟩
  · intro i1 i2 hne
    rcases threeCases i1 with rfl | rfl | rfl <;> rcases threeCases i2 with rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · exact ⟨hj0.symm, hpj0.symm⟩
    · exact ⟨hk0.symm, hpk0.symm⟩
    · exact ⟨hj0, hjp0⟩
    · exact False.elim (hne rfl)
    · exact ⟨hkj.symm, hpkj.symm⟩
    · exact ⟨hk0, hkp0⟩
    · exact ⟨hkj, hkpj⟩
    · exact False.elim (hne rfl)
  · intro x
    have hcover6 : ∀ u1 u2 u3 u4 u5 : Fin 6,
        u1 ≠ 0 → u2 ≠ 0 → u2 ≠ u1 → u3 ≠ 0 → u3 ≠ u1 → u3 ≠ u2 →
        u4 ≠ 0 → u4 ≠ u1 → u4 ≠ u2 → u4 ≠ u3 →
        u5 ≠ 0 → u5 ≠ u1 → u5 ≠ u2 → u5 ≠ u3 → u5 ≠ u4 →
        ∀ x : Fin 6, x = 0 ∨ x = u1 ∨ x = u2 ∨ x = u3 ∨ x = u4 ∨ x = u5 := by
      intro u1 u2 u3 u4 u5 h10 h20 h21 h30 h31 h32 h40 h41 h42 h43 h50 h51 h52 h53 h54 x
      have nd : [0, u1, u2, u3, u4, u5].Nodup := by
        simp [List.nodup_cons, Ne.symm h10, Ne.symm h20, Ne.symm h30, Ne.symm h40, Ne.symm h50,
              Ne.symm h21, Ne.symm h31, Ne.symm h41, Ne.symm h51,
              Ne.symm h32, Ne.symm h42, Ne.symm h52, Ne.symm h43, Ne.symm h53, Ne.symm h54]
      have hmem : x ∈ [0, u1, u2, u3, u4, u5] := by
        apply Classical.byContradiction
        intro hnotin
        have nd7 : (x :: [0, u1, u2, u3, u4, u5]).Nodup := List.nodup_cons.mpr ⟨hnotin, nd⟩
        have hsub : x :: [0, u1, u2, u3, u4, u5] ⊆ List.finRange 6 := fun y _ => List.mem_finRange y
        have hle := nd7.length_le_of_subset hsub
        simp at hle
      simpa using hmem
    rcases hcover6 (p 0) j (p j) k (p k)
        (hp 0).2 hj0 hjp0 hpj0 hpjp0 (hp j).2
        hk0 hkp0 hkj hkpj hpk0 hpkp0 hpkj hpkpj (hp k).2 x with
      h | h | h | h | h | h
    · exact ⟨0, Or.inl h⟩
    · exact ⟨0, Or.inr h⟩
    · exact ⟨1, Or.inl h⟩
    · exact ⟨1, Or.inr h⟩
    · exact ⟨2, Or.inl h⟩
    · exact ⟨2, Or.inr h⟩

theorem directionsExist (A : FinAbelianGroup) (S : SixRegCayley A)
    (hinv : ∀ r : Fin 6, ¬ A.IsInvolution (S.gens r)) :
    Nonempty (Directions A S) := by
  let p (r : Fin 6) := Classical.choose (S.gens_neg_closed r)
  have hp (r : Fin 6) : A.neg (S.gens r) = S.gens (p r) :=
    Classical.choose_spec (S.gens_neg_closed r)
  have law (i : Fin 6) : p (p i) = i ∧ p i ≠ i := by
    constructor
    · apply S.gens_inj
      rw [← hp (p i), ← hp i, A.neg_neg]
    · intro e
      exact hinv i ((A.isInvolution_iff_neg _).mpr
        ⟨S.gens_ne_zero i, (hp i).trans (congrArg S.gens e)⟩)
  have tab : row6 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) = p := by
    funext i
    rcases sixCases i with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have h := pairingTable (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)
  dsimp only at h
  rw [tab] at h
  obtain ⟨j, k, sep, cov⟩ := h law
  let v := row3 (0 : Fin 6) j k
  refine ⟨{
    dir := fun i => S.gens (v i)
    named := fun i => ⟨v i, rfl⟩
    distinct := ?_
    free := fun i => hinv (v i)
    cover := ?_
  }⟩
  · intro i l hil
    exact ⟨fun e => (sep i l hil).1 (S.gens_inj e),
      fun e => (sep i l hil).2 (S.gens_inj (e.trans (hp (v l))))⟩
  · intro r
    obtain ⟨i, hri | hri⟩ := cov r
    · exact ⟨i, Or.inl (congrArg S.gens hri)⟩
    · exact ⟨i, Or.inr ((congrArg S.gens hri).trans (hp (v i)).symm)⟩

structure DirectionQuotient (A : FinAbelianGroup) (s : Fin A.order) where
  B : FinAbelianGroup
  proj : Fin A.order → Fin B.order
  onto : ∀ y, ∃ x, proj x = y
  zero_eq : proj A.zero = B.zero
  add_eq : ∀ x y, proj (A.add x y) = B.add (proj x) (proj y)
  neg_eq : ∀ x, proj (A.neg x) = B.neg (proj x)
  same : ∀ x y, proj x = proj y ↔
    ∃ k, CyclicMember A s k ∧ A.add x k = y

private theorem finiteClasses {m : Nat} (R : Fin m → Fin m → Prop)
    (h : Equivalence R) :
    ∃ (n : Nat) (π : Fin m → Fin n) (rep : Fin n → Fin m),
      (∀ t, π (rep t) = t) ∧ ∀ x y, π x = π y ↔ R x y := by
  classical
  let select (x : Fin m) :=
    Classical.choose (show ∃ t, R x t from ⟨x, h.refl x⟩)
  have rel (x : Fin m) : R x (select x) :=
    Classical.choose_spec (show ∃ t, R x t from ⟨x, h.refl x⟩)
  have chooseEq {P Q : Fin m → Prop} (e : P = Q)
      (a : ∃ x, P x) (b : ∃ x, Q x) :
      Classical.choose a = Classical.choose b := by
    cases e
    rfl
  have const {x y : Fin m} (e : R x y) : select x = select y :=
    chooseEq (funext fun t => propext ⟨h.trans (h.symm e), h.trans e⟩) _ _
  have fixed (x : Fin m) : select (select x) = select x := (const (rel x)).symm
  let xs := (List.finRange m).filter (fun t => decide (select t = t))
  have mem (x : Fin m) : x ∈ xs ↔ select x = x := by
    simp [xs, List.mem_finRange]
  have nd : xs.Nodup := List.Pairwise.filter _ (List.nodup_finRange m)
  let π (x : Fin m) : Fin xs.length :=
    ⟨xs.idxOf (select x), List.idxOf_lt_length_iff.mpr ((mem _).mpr (fixed x))⟩
  let rep (i : Fin xs.length) : Fin m := xs[i.val]
  have eval (x : Fin m) : rep (π x) = select x := List.getElem_idxOf (π x).isLt
  have inj : Function.Injective rep := by
    intro i j e
    exact Fin.ext (nd.eq_of_getElem_eq i.isLt j.isLt e)
  refine ⟨xs.length, π, rep, ?_, ?_⟩
  · intro t
    apply inj
    exact (eval _).trans ((mem _).mp (List.getElem_mem t.isLt))
  · intro x y
    constructor
    · intro e
      have he := (eval x).symm.trans ((congrArg rep e).trans (eval y))
      exact h.trans (rel x) (he.symm ▸ h.symm (rel y))
    · intro e
      apply inj
      rw [eval, eval, const e]

private theorem quotientExists (A : FinAbelianGroup) (s : Fin A.order) :
    Nonempty (DirectionQuotient A s) := by
  let R (x y : Fin A.order) := ∃ k, CyclicMember A s k ∧ A.add x k = y
  have eqv : Equivalence R := by
    constructor
    · intro x
      exact ⟨A.zero, .zero, A.add_zero x⟩
    · rintro x y ⟨k, hk, rfl⟩
      exact ⟨A.neg k, .minus hk, by rw [A.add_assoc, A.add_right_neg, A.add_zero]⟩
    · rintro x y z ⟨k, hk, rfl⟩ ⟨l, hl, rfl⟩
      exact ⟨A.add k l, .plus hk hl, (A.add_assoc x k l).symm⟩
  obtain ⟨n, π, rep, sec, same⟩ := finiteClasses R eqv
  have onto (i : Fin n) : ∃ x, π x = i := ⟨rep i, sec i⟩
  have repr (x : Fin A.order) : R x (rep (π x)) := (same ..).mp (sec _).symm
  let add (i j : Fin n) := π (A.add (rep i) (rep j))
  let neg (i : Fin n) := π (A.neg (rep i))
  have plus (x y : Fin A.order) : π (A.add x y) = add (π x) (π y) := by
    apply (same ..).mpr
    obtain ⟨k, hk, ek⟩ := repr x
    obtain ⟨l, hl, el⟩ := repr y
    refine ⟨A.add k l, .plus hk hl, ?_⟩
    rw [← ek, ← el]
    ac_rfl
  have minus (x : Fin A.order) : π (A.neg x) = neg (π x) := by
    apply (same ..).mpr
    obtain ⟨k, hk, ek⟩ := repr x
    exact ⟨A.neg k, .minus hk, by rw [← ek, A.neg_add]⟩
  let B : FinAbelianGroup := {
    order := n
    order_pos := (π A.zero).pos
    zero := π A.zero
    add := add
    neg := neg
    add_assoc := by
      intro i j k
      obtain ⟨x, rfl⟩ := onto i
      obtain ⟨y, rfl⟩ := onto j
      obtain ⟨z, rfl⟩ := onto k
      simp only [← plus, A.add_assoc]
    add_comm := by
      intro i j
      obtain ⟨x, rfl⟩ := onto i
      obtain ⟨y, rfl⟩ := onto j
      rw [← plus, ← plus, A.add_comm]
    zero_add := by
      intro i
      obtain ⟨x, rfl⟩ := onto i
      rw [← plus, A.zero_add]
    add_left_neg := by
      intro i
      obtain ⟨x, rfl⟩ := onto i
      rw [← minus, ← plus, A.add_left_neg]
  }
  exact ⟨⟨B, π, onto, rfl, plus, minus, same⟩⟩

noncomputable def quotient (A : FinAbelianGroup) (s : Fin A.order) :
    DirectionQuotient A s :=
  Classical.choice (quotientExists A s)

theorem DirectionQuotient.kernel {A : FinAbelianGroup} {s : Fin A.order}
    (Q : DirectionQuotient A s) (x : Fin A.order) :
    CyclicMember A s x ↔ Q.proj x = Q.B.zero := by
  rw [← Q.zero_eq]
  constructor
  · intro h
    exact ((Q.same A.zero x).mpr ⟨x, h, A.zero_add x⟩).symm
  · intro h
    obtain ⟨k, hk, ek⟩ := (Q.same A.zero x).mp h.symm
    rw [A.zero_add] at ek
    exact ek ▸ hk

theorem DirectionQuotient.mapMember {A : FinAbelianGroup} {s u v : Fin A.order}
    (Q : DirectionQuotient A s) (h : CyclicMember A u v) :
    CyclicMember Q.B (Q.proj u) (Q.proj v) := by
  induction h with
  | zero => rw [Q.zero_eq]; exact .zero
  | generator => exact .generator
  | plus _ _ ih ik => rw [Q.add_eq]; exact .plus ih ik
  | minus _ ih => rw [Q.neg_eq]; exact .minus ih

def IndexTwo {A : FinAbelianGroup} {S : SixRegCayley A}
    (D : Directions A S) (i : Fin 3) : Prop :=
  (quotient A (D.dir i)).B.order = 2 ∧
  ∀ x, ComplementMember A S (D.dir i) x

def LargeIndex {A : FinAbelianGroup} {S : SixRegCayley A}
    (D : Directions A S) (i : Fin 3) : Prop :=
  4 ≤ (quotient A (D.dir i)).B.order ∧
  ∀ j, j ≠ i → ¬ CyclicMember A (D.dir i) (A.add (D.dir j) (D.dir j))

def DoubledTriangle {A : FinAbelianGroup} {S : SixRegCayley A}
    (D : Directions A S) (i : Fin 3) : Prop :=
  (quotient A (D.dir i)).B.order = 3 ∧
  ∀ j, j ≠ i → ¬ CyclicMember A (D.dir i) (D.dir j)

end ZeroInv

structure ZeroInvBaselines : Prop where
  smallQuartic : SmallQuarticFibreHypothesis
  oddOrder : ∀ (A : FinAbelianGroup) (S : SixRegCayley A),
    A.order % 2 = 1 → HasThreeHamiltonDecomp A S
  circulants : ∀ (A : FinAbelianGroup) (S : SixRegCayley A),
    ZeroInv.CyclicGroup A → HasThreeHamiltonDecomp A S
  indexTwo : ∀ (A : FinAbelianGroup) (S : SixRegCayley A)
    (D : ZeroInv.Directions A S) (i : Fin 3),
    ZeroInv.IndexTwo D i → HasThreeHamiltonDecomp A S
  largeIndex : ∀ (A : FinAbelianGroup) (S : SixRegCayley A)
    (D : ZeroInv.Directions A S) (i : Fin 3),
    A.order % 2 = 0 → ZeroInv.LargeIndex D i → HasThreeHamiltonDecomp A S
  doubledTriangle : ∀ (A : FinAbelianGroup) (S : SixRegCayley A)
    (D : ZeroInv.Directions A S) (i : Fin 3),
    ZeroInv.DoubledTriangle D i → HasThreeHamiltonDecomp A S

namespace ZeroInv

local instance (A : FinAbelianGroup) : Std.Associative A.add := ⟨A.add_assoc⟩
local instance (A : FinAbelianGroup) : Std.Commutative A.add := ⟨A.add_comm⟩

structure Closed (B : FinAbelianGroup) (P : Fin B.order → Prop) : Prop where
  zero : P B.zero
  plus : ∀ {x y}, P x → P y → P (B.add x y)
  minus : ∀ {x}, P x → P (B.neg x)

def GeneratePair (B : FinAbelianGroup) (u v : Fin B.order) : Prop :=
  ∀ (P : Fin B.order → Prop), Closed B P → P u → P v → ∀ x, P x

private theorem projectedGenerators {A : FinAbelianGroup} {S : SixRegCayley A}
    (D : Directions A S) (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (Q : DirectionQuotient A (D.dir i)) :
    GeneratePair Q.B (Q.proj (D.dir j)) (Q.proj (D.dir k)) := by
  intro P cl hj hk
  have exhaust : ∀ a b c l : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      l = a ∨ l = b ∨ l = c := by decide
  have pos (l : Fin 3) : P (Q.proj (D.dir l)) := by
    rcases exhaust i j k l ij ik jk with e | e | e
    · rw [e, (Q.kernel _).mp CyclicMember.generator]
      exact cl.zero
    · exact e.symm ▸ hj
    · exact e.symm ▸ hk
  have step (r : Fin 6) : P (Q.proj (S.gens r)) := by
    obtain ⟨l, e | e⟩ := D.cover r
    · rw [e]
      exact pos l
    · rw [e, Q.neg_eq]
      exact cl.minus (pos l)
  have walk {x y : Fin A.order} (w : CayleyReach A S.gens x y) :
      P (Q.proj x) → P (Q.proj y) := by
    induction w with
    | refl => exact fun h => h
    | step _ he ih =>
      intro h
      obtain ⟨r, er⟩ := he
      rw [← er, Q.add_eq]
      exact cl.plus (ih h) (step r)
  intro z
  obtain ⟨x, rfl⟩ := Q.onto z
  exact walk (S.connected A.zero x) (Q.zero_eq.symm ▸ cl.zero)

private theorem twoSpan {B : FinAbelianGroup} {x y : Fin B.order}
    (hx : B.add x x = B.zero) (h : CyclicMember B x y) :
    y = B.zero ∨ y = x := by
  have nx : B.neg x = x :=
    B.add_left_cancel ((B.add_right_neg x).trans hx.symm)
  induction h with
  | zero => exact Or.inl rfl
  | generator => exact Or.inr rfl
  | plus _ _ ih ik =>
    rcases ih with h | h <;> rcases ik with g | g <;>
      rw [h, g] <;>
      first
      | exact Or.inl (B.zero_add _)
      | exact Or.inr (B.zero_add _)
      | exact Or.inr (B.add_zero _)
      | exact Or.inl hx
  | minus _ ih =>
    rcases ih with h | h
    · rw [h]
      exact Or.inl B.neg_zero
    · rw [h]
      exact Or.inr nx

structure QuotientChart {n : Nat} [NeZero n] (B : FinAbelianGroup)
    (op : Fin n → Fin n → Fin n) where
  elem : Fin n → Fin B.order
  bijective : IsBijective elem
  origin : elem 0 = B.zero
  plus : ∀ i j, B.add (elem i) (elem j) = elem (op i j)

inductive QuotientShape (B : FinAbelianGroup) (u v : Fin B.order) : Prop where
  | cyclicTwo :
      QuotientChart B (fun i j : Fin 2 => i + j) → QuotientShape B u v
  | cyclicFour (C : QuotientChart B (fun i j : Fin 4 => i + j)) :
      C.elem 2 = u → C.elem 1 = v → QuotientShape B u v
  | klein (C : QuotientChart B tbXor) :
      C.elem 2 = u → C.elem 1 = v → QuotientShape B u v

private theorem chartOnto {n : Nat} [NeZero n] {B : FinAbelianGroup}
    {u v : Fin B.order} (gen : GeneratePair B u v)
    (e : Fin n → Fin B.order) (op : Fin n → Fin n → Fin n) (inv : Fin n → Fin n)
    (hz : e 0 = B.zero) (hp : ∀ i j, B.add (e i) (e j) = e (op i j))
    (hr : ∀ i, op i (inv i) = 0)
    (hu : ∃ i, e i = u) (hv : ∃ i, e i = v) :
    ∀ y, ∃ i, e i = y := by
  refine gen (fun y => ∃ i, e i = y) ⟨⟨0, hz⟩, ?_, ?_⟩ hu hv
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨op i j, (hp i j).symm⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨inv i, ?_⟩
    apply B.add_left_cancel (x := e i)
    rw [hp, hr, hz, B.add_right_neg]

private theorem makeTwo {B : FinAbelianGroup} {u v : Fin B.order}
    (gen : GeneratePair B u v) (x : Fin B.order)
    (hne : x ≠ B.zero) (hx : B.add x x = B.zero)
    (hu : u = B.zero ∨ u = x) (hv : v = B.zero ∨ v = x) :
    QuotientShape B u v := by
  let e (i : Fin 2) := if i = 0 then B.zero else x
  have mem {y : Fin B.order} (h : y = B.zero ∨ y = x) : ∃ i, e i = y := by
    rcases h with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hp (i j : Fin 2) : B.add (e i) (e j) = e (i + j) := by
    rcases twoCases i with rfl | rfl <;> rcases twoCases j with rfl | rfl <;>
      first | exact B.zero_add _ | exact B.add_zero _ | exact hx
  have hi : Function.Injective e := by
    intro i j h
    rcases twoCases i with rfl | rfl <;> rcases twoCases j with rfl | rfl <;>
      first | rfl | exact False.elim (hne h) | exact False.elim (hne h.symm)
  have hr : ∀ i : Fin 2, i + i = 0 := by decide
  exact .cyclicTwo ⟨e, ⟨fun _ _ h => hi h,
    chartOnto gen e (· + ·) id rfl hp hr (mem hu) (mem hv)⟩, rfl, hp⟩

private theorem row4Inj {T : Type} {a b c d : T}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Function.Injective (row4 a b c d) := by
  intro i j h
  rcases fourCases i with rfl | rfl | rfl | rfl <;>
    rcases fourCases j with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | exact False.elim (ab h) | exact False.elim (ab h.symm)
    | exact False.elim (ac h) | exact False.elim (ac h.symm)
    | exact False.elim (ad h) | exact False.elim (ad h.symm)
    | exact False.elim (bc h) | exact False.elim (bc h.symm)
    | exact False.elim (bd h) | exact False.elim (bd h.symm)
    | exact False.elim (cd h) | exact False.elim (cd h.symm)

private def fourLaw (carry : Bool) (i j : Fin 4) : Fin 4 :=
  if carry then i + j else tbXor i j

private theorem makeFour (carry : Bool) {B : FinAbelianGroup} {u v : Fin B.order}
    (gen : GeneratePair B u v) (u0 : u ≠ B.zero) (v0 : v ≠ B.zero) (uv : u ≠ v)
    (hu : B.add u u = B.zero)
    (hv : B.add v v = if carry then u else B.zero) :
    ∃ C : QuotientChart B (fourLaw carry), C.elem 2 = u ∧ C.elem 1 = v := by
  let e := row4 B.zero v u (B.add u v)
  have w0 : B.add u v ≠ B.zero := fun h =>
    uv (B.add_left_cancel (h.trans hu.symm)).symm
  have wu : B.add u v ≠ u := fun h =>
    v0 (B.add_left_cancel (h.trans (B.add_zero u).symm))
  have wv : B.add u v ≠ v := fun h =>
    u0 (B.add_right_cancel (h.trans (B.zero_add v).symm))
  have hi : Function.Injective e :=
    row4Inj (Ne.symm v0) (Ne.symm u0) (Ne.symm w0)
      (Ne.symm uv) (Ne.symm wv) (Ne.symm wu)
  have uw : B.add u (B.add u v) = v := by
    rw [← B.add_assoc, hu, B.zero_add]
  have vw : B.add v (B.add u v) = if carry then B.zero else u := by
    calc
      B.add v (B.add u v) = B.add u (B.add v v) := by ac_rfl
      _ = _ := by rw [hv]; cases carry <;> first | exact B.add_zero u | exact hu
  have ww : B.add (B.add u v) (B.add u v) = if carry then u else B.zero := by
    calc
      B.add (B.add u v) (B.add u v) = B.add (B.add u u) (B.add v v) := by ac_rfl
      _ = _ := by rw [hu, B.zero_add, hv]
  have hp (i j : Fin 4) : B.add (e i) (e j) = e (fourLaw carry i j) := by
    cases carry <;> rcases fourCases i with rfl | rfl | rfl | rfl <;>
      rcases fourCases j with rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | exact B.zero_add _
      | exact B.add_zero _
      | exact B.add_comm _ _
      | exact hu | exact hv | exact uw | exact vw | exact ww
      | exact (B.add_comm _ _).trans uw
      | exact (B.add_comm _ _).trans vw
  let inv (i : Fin 4) := if carry then row4 (0 : Fin 4) 3 2 1 i else i
  have hr (i : Fin 4) : fourLaw carry i (inv i) = 0 := by
    cases carry <;> rcases fourCases i with rfl | rfl | rfl | rfl <;> decide
  exact ⟨⟨e, ⟨fun _ _ h => hi h,
    chartOnto gen e (fourLaw carry) inv rfl hp hr ⟨2, rfl⟩ ⟨1, rfl⟩⟩,
    rfl, hp⟩, rfl, rfl⟩

private theorem classifyPair {B : FinAbelianGroup} {u v : Fin B.order}
    (gen : GeneratePair B u v) (large : ∃ z, z ≠ B.zero)
    (hu : B.add u u = B.zero) (hv : B.add v v = B.zero ∨ B.add v v = u) :
    QuotientShape B u v := by
  by_cases vv : B.add v v = B.zero
  · by_cases u0 : u = B.zero
    · by_cases v0 : v = B.zero
      · obtain ⟨z, hz⟩ := large
        have cl : Closed B (fun x => x = B.zero) := by
          constructor
          · rfl
          · rintro _ _ rfl rfl
            exact B.zero_add _
          · rintro _ rfl
            exact B.neg_zero
        exact False.elim (hz (gen _ cl u0 v0 z))
      · exact makeTwo gen v v0 vv (Or.inl u0) (Or.inr rfl)
    · by_cases v0 : v = B.zero
      · exact makeTwo gen u u0 hu (Or.inr rfl) (Or.inl v0)
      · by_cases uv : u = v
        · exact makeTwo gen u u0 hu (Or.inr rfl) (Or.inr uv.symm)
        · obtain ⟨C, c2, c1⟩ := makeFour false gen u0 v0 uv hu vv
          exact .klein C c2 c1
  · have e : B.add v v = u := hv.resolve_left vv
    have u0 : u ≠ B.zero := fun h => vv (e.trans h)
    have v0 : v ≠ B.zero := by
      intro h
      apply vv
      rw [h, B.zero_add]
    have uv : u ≠ v := by
      intro h
      apply vv
      simpa only [← h] using hu
    obtain ⟨C, c2, c1⟩ := makeFour true gen u0 v0 uv hu e
    exact .cyclicFour C c2 c1

def Residual {A : FinAbelianGroup} {S : SixRegCayley A} (D : Directions A S) : Prop :=
  (∀ i, ∃ j, j ≠ i ∧ CyclicMember A (D.dir i) (A.add (D.dir j) (D.dir j))) ∧
  ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    let Q := quotient A (D.dir i)
    QuotientShape Q.B (Q.proj (D.dir j)) (Q.proj (D.dir k))

private theorem threeBound {n : Nat} {a b c : Fin n}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : 3 ≤ n := by
  have h₁ : a.val ≠ b.val := fun h => ab (Fin.ext h)
  have h₂ : a.val ≠ c.val := fun h => ac (Fin.ext h)
  have h₃ : b.val ≠ c.val := fun h => bc (Fin.ext h)
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  omega

private theorem arrowPath (f : Fin 3 → Fin 3) (h : ∀ i, f i ≠ i) :
    ∃ i, f (f i) ≠ i := by
  have finite : ∀ a b c : Fin 3,
      (∀ i, row3 a b c i ≠ i) → ∃ i, row3 a b c (row3 a b c i) ≠ i := by decide
  have e : row3 (f 0) (f 1) (f 2) = f := by
    funext i
    rcases threeCases i with rfl | rfl | rfl <;> rfl
  have t := finite (f 0) (f 1) (f 2)
  rw [e] at t
  exact t h

theorem residual_quotients {A : FinAbelianGroup} {S : SixRegCayley A}
    (D : Directions A S) (nc : ¬ CyclicGroup A)
    (nl : ∀ i, ¬ LargeIndex D i) (nt : ∀ i, ¬ DoubledTriangle D i) :
    Residual D := by
  classical
  have arrows (i : Fin 3) :
      ∃ j, j ≠ i ∧ CyclicMember A (D.dir i) (A.add (D.dir j) (D.dir j)) := by
    apply Classical.byContradiction
    intro no
    have missing (j : Fin 3) (ji : j ≠ i) :
        ¬ CyclicMember A (D.dir i) (A.add (D.dir j) (D.dir j)) :=
      fun h => no ⟨j, ji, h⟩
    have other : ∀ l : Fin 3, ∃ j : Fin 3, j ≠ l := by decide
    obtain ⟨j, ji⟩ := other i
    let Q := quotient A (D.dir i)
    let x := Q.proj (D.dir j)
    have nz : Q.B.add x x ≠ Q.B.zero := fun e =>
      missing j ji ((Q.kernel _).mpr ((Q.add_eq _ _).trans e))
    have x0 : x ≠ Q.B.zero := by
      intro h
      apply nz
      rw [h, Q.B.zero_add]
    have xx : x ≠ Q.B.add x x := fun e =>
      x0 (Q.B.add_left_cancel ((Q.B.add_zero x).trans e)).symm
    have bound : 3 ≤ Q.B.order := threeBound (Ne.symm x0) (Ne.symm nz) xx
    by_cases big : 4 ≤ Q.B.order
    · exact nl i ⟨big, missing⟩
    · exact nt i ⟨by change Q.B.order = 3; omega,
        fun l li hm => missing l li (.plus hm hm)⟩
  let f (i : Fin 3) := Classical.choose (arrows i)
  have hf (i : Fin 3) :
      f i ≠ i ∧ CyclicMember A (D.dir i) (A.add (D.dir (f i)) (D.dir (f i))) :=
    Classical.choose_spec (arrows i)
  obtain ⟨i, path⟩ := arrowPath f (fun l => (hf l).1)
  let j := f i
  let k := f j
  have ij : i ≠ j := Ne.symm (hf i).1
  have ik : i ≠ k := Ne.symm path
  have jk : j ≠ k := Ne.symm (hf j).1
  let Q := quotient A (D.dir i)
  let u := Q.proj (D.dir j)
  let v := Q.proj (D.dir k)
  have hu : Q.B.add u u = Q.B.zero :=
    (Q.add_eq _ _).symm.trans ((Q.kernel _).mp (hf i).2)
  have hv : CyclicMember Q.B u (Q.B.add v v) := by
    rw [← Q.add_eq]
    exact Q.mapMember (hf j).2
  have large : ∃ z, z ≠ Q.B.zero := by
    apply Classical.byContradiction
    intro h
    apply nc
    refine ⟨D.dir i, fun x => (Q.kernel x).mpr ?_⟩
    exact Classical.byContradiction (fun he => h ⟨Q.proj x, he⟩)
  exact ⟨arrows, i, j, k, ij, ik, jk,
    classifyPair (projectedGenerators D i j k ij ik jk Q) large hu (twoSpan hu hv)⟩

theorem baseline_or_residual (base : ZeroInvBaselines) (A : FinAbelianGroup)
    (S : SixRegCayley A) (hinv : ∀ i : Fin 6, ¬ A.IsInvolution (S.gens i)) :
    HasThreeHamiltonDecomp A S ∨ ∃ D : Directions A S, Residual D := by
  classical
  obtain ⟨D⟩ := directionsExist A S hinv
  by_cases odd : A.order % 2 = 1
  · exact Or.inl (base.oddOrder A S odd)
  by_cases cg : CyclicGroup A
  · exact Or.inl (base.circulants A S cg)
  by_cases small : ∃ i : Fin 3, ∃ xs : Fin 16 → Fin A.order,
      ∀ v, ComplementMember A S (D.dir i) v → ∃ t, xs t = v
  · obtain ⟨i, h⟩ := small
    obtain ⟨r, er⟩ := D.named i
    have nz : D.dir i ≠ A.zero := er ▸ S.gens_ne_zero r
    exact Or.inl (base.smallQuartic A S (D.dir i) (D.named i)
      (fun e => D.free i ⟨nz, e⟩) h)
  by_cases two : ∃ i, IndexTwo D i
  · obtain ⟨i, h⟩ := two
    exact Or.inl (base.indexTwo A S D i h)
  by_cases big : ∃ i, LargeIndex D i
  · obtain ⟨i, h⟩ := big
    exact Or.inl (base.largeIndex A S D i (by omega) h)
  by_cases tri : ∃ i, DoubledTriangle D i
  · obtain ⟨i, h⟩ := tri
    exact Or.inl (base.doubledTriangle A S D i h)
  exact Or.inr ⟨D, residual_quotients D cg
    (fun i h => big ⟨i, h⟩) (fun i h => tri ⟨i, h⟩)⟩

def multiple (A : FinAbelianGroup) (a : Fin A.order) : Nat → Fin A.order
  | 0 => A.zero
  | i + 1 => A.add (multiple A a i) a

def layerVertex (A : FinAbelianGroup) (a h : Fin A.order) (i : Nat) : Fin A.order :=
  A.add h (multiple A a i)

theorem layer_wrap (A : FinAbelianGroup) (a h : Fin A.order) {d : Nat} (hd : 0 < d) :
    A.add (layerVertex A a h (d - 1)) a =
      layerVertex A a (A.add h (multiple A a d)) 0 := by
  cases d with
  | zero => omega
  | succ d => simpa [layerVertex, multiple, A.add_zero] using
      A.add_assoc h (multiple A a d) a

inductive Walk {T : Type} (E : T → T → Prop) : T → T → Prop where
  | stay (x : T) : Walk E x x
  | edge {x y : T} : E x y → Walk E x y
  | back {x y : T} : Walk E x y → Walk E y x
  | join {x y z : T} : Walk E x y → Walk E y z → Walk E x z

private theorem walkMap {T U : Type} {E : T → T → Prop} {F : U → U → Prop}
    (f : T → U) (he : ∀ {x y}, E x y → Walk F (f x) (f y))
    {x y : T} (w : Walk E x y) : Walk F (f x) (f y) := by
  induction w with
  | stay _ => exact .stay _
  | edge h => exact he h
  | back _ ih => exact .back ih
  | join _ _ ih ik => exact .join ih ik

private theorem walkConstant {T U : Type} {E : T → T → Prop} (f : T → U)
    (he : ∀ {x y}, E x y → f x = f y) {x y : T} (w : Walk E x y) :
    f x = f y := by
  induction w with
  | stay _ => rfl
  | edge h => exact he h
  | back _ ih => exact ih.symm
  | join _ _ ih ik => exact ih.trans ik

/-- Restoring any specified wrap after contracting the open components. -/
theorem restore_edges {T U : Type} (π : T → U) (onto : ∀ u, ∃ x, π x = u)
    (inside wrap : T → T → Prop)
    (parts : ∀ x y, Walk inside x y ↔ π x = π y) (x y : T) :
    Walk (fun a b => inside a b ∨ wrap a b) x y ↔
      Walk (fun i j => ∃ a b, π a = i ∧ π b = j ∧ wrap a b) (π x) (π y) := by
  let E (a b : T) := inside a b ∨ wrap a b
  let F (i j : U) := ∃ a b, π a = i ∧ π b = j ∧ wrap a b
  have within {a b : T} (e : π a = π b) : Walk E a b :=
    walkMap (E := inside) (F := E) id (fun h => Walk.edge (Or.inl h)) ((parts a b).mpr e)
  constructor
  · apply walkMap π
    intro a b h
    rcases h with h | h
    · rw [(parts a b).mp (.edge h)]
      exact .stay _
    · exact .edge ⟨a, b, rfl, rfl, h⟩
  · intro h
    have lift {i j : U} (p : Walk F i j) :
        ∀ a b, π a = i → π b = j → Walk E a b := by
      induction p with
      | stay _ =>
        intro a b ea eb
        exact within (ea.trans eb.symm)
      | edge e =>
        intro a b ea eb
        obtain ⟨l, r, el, er, link⟩ := e
        exact .join (within (ea.trans el.symm))
          (.join (.edge (Or.inr link)) (within (er.trans eb.symm)))
      | back _ ih =>
        intro a b ea eb
        exact .back (ih b a eb ea)
      | @join u m v _ _ ih ik =>
        intro a b ea eb
        obtain ⟨c, ec⟩ := onto m
        exact .join (ih a c ea ec) (ik c b ec eb)
    exact lift h x y rfl rfl

namespace Strip

def selected (w i k : Nat) : Prop := k < w ∧ k % 2 = i % 2

def covered (w i j : Nat) : Prop :=
  ∃ k, selected w i k ∧ (j = k ∨ j = k + 1)

def freeLabel (w i : Nat) : Nat := if i % 2 = 0 then w else 0

def tailAt (i j : Nat) : Nat := if j % 2 = i % 2 then j else j - 1

theorem selection_complement {w i j : Nat} (he : w % 2 = 0) (hj : j ≤ w) :
    covered w i j ↔ j ≠ freeLabel w i := by
  constructor
  · rintro ⟨k, ⟨hk, hp⟩, e | e⟩ <;> subst j <;>
      unfold freeLabel <;> split <;> omega
  · intro h
    by_cases p : j % 2 = i % 2
    · refine ⟨j, ⟨?_, p⟩, Or.inl rfl⟩
      unfold freeLabel at h
      split at h <;> omega
    · have pos : 0 < j := by
        unfold freeLabel at h
        split at h <;> omega
      exact ⟨j - 1, ⟨by omega, by omega⟩, Or.inr (by omega)⟩

private theorem freeBound (w i : Nat) : freeLabel w i ≤ w := by
  unfold freeLabel
  split <;> omega

private theorem tails {w i k : Nat} (hs : selected w i k) :
    tailAt i k = k ∧ tailAt i (k + 1) = k := by
  obtain ⟨_, hp⟩ := hs
  have hn : (k + 1) % 2 ≠ i % 2 := by omega
  simp [tailAt, hp, hn]

/-- Coordinates within a single simple label path are `(layer, path index)`. -/
inductive Arc (d w : Nat) : Nat × Nat → Nat × Nat → Prop where
  | lower {i k : Nat} : i + 1 < d → selected w i k →
      Arc d w (i, k) (i, k + 1)
  | upper {i k : Nat} : i + 1 < d → selected w i k →
      Arc d w (i + 1, k) (i + 1, k + 1)
  | straight {i j : Nat} : i + 1 < d → j ≤ w → ¬ covered w i j →
      Arc d w (i, j) (i + 1, j)

inductive Component where
  | through
  | bottom (tail : Nat)
  | top (tail : Nat)
  deriving DecidableEq

def endClass (cap : Nat → Component) (w i j : Nat) : Component :=
  if j = freeLabel w i then .through else cap (tailAt i j)

def component (d w : Nat) (p : Nat × Nat) : Component :=
  if p.1 = 0 then endClass .bottom w 0 p.2
  else if p.1 + 1 = d then endClass .top w (d - 2) p.2
  else .through

private theorem capEdge (cap : Nat → Component) {w i k : Nat}
    (he : w % 2 = 0) (hs : selected w i k) :
    endClass cap w i k = endClass cap w i (k + 1) := by
  have hk := hs.1
  have l := (selection_complement (i := i) he (show k ≤ w by omega)).mp
    ⟨k, hs, Or.inl rfl⟩
  have r := (selection_complement (i := i) he (show k + 1 ≤ w by omega)).mp
    ⟨k, hs, Or.inr rfl⟩
  simp [endClass, l, r, (tails hs).1, (tails hs).2]

private theorem lowerClass {d w i j : Nat} (h : i + 1 < d) :
    component d w (i, j) =
      if i = 0 then endClass .bottom w 0 j else .through := by
  simp [component, Nat.ne_of_lt h]

private theorem upperClass {d w i j : Nat} :
    component d w (i + 1, j) =
      if i + 2 = d then endClass .top w i j else .through := by
  by_cases h : i + 2 = d
  · have e : d - 2 = i := by omega
    simp [component, h, e]
  · simp [component, h]

private theorem arcClass {d w : Nat} (he : w % 2 = 0) {a b : Nat × Nat}
    (h : Arc d w a b) : component d w a = component d w b := by
  cases h with
  | @lower i k hd hs =>
    rw [lowerClass hd, lowerClass hd]
    by_cases hi : i = 0
    · subst i
      simpa using capEdge Component.bottom he hs
    · simp [hi]
  | @upper i k hd hs =>
    rw [upperClass, upperClass]
    by_cases hi : i + 2 = d
    · simpa [hi] using capEdge Component.top he hs
    · simp [hi]
  | @straight i j hd hj hf =>
    have eq : j = freeLabel w i :=
      Classical.byContradiction (fun ne => hf ((selection_complement he hj).mpr ne))
    subst j
    rw [lowerClass hd, upperClass]
    by_cases hi : i = 0
    · subst i
      simp [endClass]
    · simp [hi, endClass]

private theorem freeArc {d w : Nat} (he : w % 2 = 0) (i : Nat) (hi : i + 1 < d) :
    Arc d w (i, freeLabel w i) (i + 1, freeLabel w i) :=
  .straight hi (freeBound w i)
    (fun h => ((selection_complement he (freeBound w i)).mp h) rfl)

private theorem interior {d w i : Nat} (lo : 0 < i) (hi : i + 1 < d)
    (x y : Nat) (hx : x ≤ w) (hy : y ≤ w) : Walk (Arc d w) (i, x) (i, y) := by
  have adj (k : Nat) (hk : k < w) : Arc d w (i, k) (i, k + 1) := by
    by_cases eq : k % 2 = i % 2
    · exact .lower hi ⟨hk, eq⟩
    · have ei : i - 1 + 1 = i := by omega
      have e : Arc d w (i - 1 + 1, k) (i - 1 + 1, k + 1) :=
        .upper (by omega) ⟨hk, by omega⟩
      simpa only [ei] using e
  have fromZero : ∀ k, k ≤ w → Walk (Arc d w) (i, 0) (i, k) := by
    intro k
    induction k with
    | zero => exact fun _ => .stay _
    | succ k ih =>
      intro hk
      exact .join (ih (by omega)) (.edge (adj k (by omega)))
  exact .join (.back (fromZero x hx)) (fromZero y hy)

private theorem toCut {d w : Nat} (he : w % 2 = 0) :
    ∀ i, i + 1 < d → Walk (Arc d w) (0, w) (i, freeLabel w i) := by
  intro i
  induction i with
  | zero => exact fun _ => .stay _
  | succ i ih =>
    intro hi
    exact .join (ih (by omega))
      (.join (.edge (freeArc he i (by omega)))
        (interior (by omega) hi _ _ (freeBound w i) (freeBound w (i + 1))))

private def anchor (d w : Nat) : Component → Nat × Nat
  | .through => (0, w)
  | .bottom k => (0, k)
  | .top k => (d - 1, k)

private theorem fromTail {d w i l j : Nat} (he : w % 2 = 0) (hj : j ≤ w)
    (hne : j ≠ freeLabel w i)
    (liftEdge : ∀ k, selected w i k → Arc d w (l, k) (l, k + 1)) :
    Walk (Arc d w) (l, tailAt i j) (l, j) := by
  obtain ⟨k, hs, ek | ek⟩ := (selection_complement he hj).mpr hne
  · subst j
    rw [(tails hs).1]
    exact .stay _
  · subst j
    rw [(tails hs).2]
    exact .edge (liftEdge k hs)

private theorem fromAnchor {d w : Nat} (hd : 2 ≤ d) (he : w % 2 = 0)
    (i j : Nat) (hi : i < d) (hj : j ≤ w) :
    Walk (Arc d w) (anchor d w (component d w (i, j))) (i, j) := by
  by_cases h0 : i = 0
  · subst i
    by_cases hf : j = freeLabel w 0
    · subst j
      simpa [component, endClass, anchor, freeLabel] using
        (Walk.stay (E := Arc d w) (0, w))
    · have h := fromTail (d := d) (l := 0) he hj hf
          (fun _ hs => Arc.lower (by omega) hs)
      simpa [component, endClass, hf, anchor] using h
  · by_cases ht : i + 1 = d
    · have ei : d - 2 + 1 = i := by omega
      have last : d - 1 = i := by omega
      by_cases hf : j = freeLabel w (d - 2)
      · have h := Walk.join (toCut he (d - 2) (by omega : d - 2 + 1 < d))
            (Walk.edge (freeArc (d := d) he (d - 2) (by omega)))
        have key : component d w (i, j) = .through := by
          simp [component, h0, ht, endClass, hf]
        rw [key]
        simpa only [anchor, ei, hf] using h
      · have h := fromTail (d := d) (l := i) he hj hf
            (fun k hs => by
              have e := Arc.upper (d := d) (by omega : d - 2 + 1 < d) hs
              simpa only [ei] using e)
        simpa [component, h0, ht, endClass, hf, anchor, last] using h
    · have hi2 : i + 1 < d := by omega
      have h := Walk.join (toCut he i hi2)
        (interior (by omega) hi2 _ j (freeBound w i) hj)
      simpa [component, h0, ht, anchor] using h

theorem boundary_pairing {d w : Nat} (hd : 2 ≤ d) (he : w % 2 = 0)
    {i j k l : Nat} (hi : i < d) (hj : j ≤ w) (hk : k < d) (hl : l ≤ w) :
    Walk (Arc d w) (i, j) (k, l) ↔
      component d w (i, j) = component d w (k, l) := by
  constructor
  · exact walkConstant (component d w) (arcClass he)
  · intro eq
    have a := fromAnchor hd he i j hi hj
    have b := fromAnchor hd he k l hk hl
    rw [eq] at a
    exact .join (.back a) b

theorem end_parity (cap : Nat → Component) {i k : Nat} (h : i % 2 = k % 2)
    (w j : Nat) : endClass cap w i j = endClass cap w k j := by
  simp only [endClass, freeLabel, tailAt, h]
  rfl

theorem straight_off_path {T : Type} {d i j : Nat} (hi : i < d) (hj : j < d)
    (x y : T) :
    Walk (fun a b : Nat × T => a.1 + 1 = b.1 ∧ b.1 < d ∧ a.2 = b.2)
      (i, x) (j, y) ↔ x = y := by
  let E (a b : Nat × T) := a.1 + 1 = b.1 ∧ b.1 < d ∧ a.2 = b.2
  have column (v : T) : ∀ k, k < d → Walk E (0, v) (k, v) := by
    intro k
    induction k with
    | zero => exact fun _ => .stay _
    | succ k ih =>
      intro hk
      exact .join (ih (by omega)) (.edge ⟨rfl, hk, rfl⟩)
  constructor
  · exact walkConstant Prod.snd (fun h => h.2.2)
  · rintro rfl
    exact .join (.back (column x i hi)) (column x j hj)

inductive Port where
  | bottomX (i : Fin 3)
  | bottomY (i : Fin 3)
  | topY (i : Fin 3)
  | topX (i : Fin 3)

def capStep (nextX prevY : Fin 3 → Fin 3) : Port → Port
  | .bottomX i => .bottomY i
  | .bottomY i => .topY (prevY i)
  | .topY i => .topX i
  | .topX i => .bottomX (nextX i)

theorem cap_return (nextX prevY : Fin 3 → Fin 3) (i : Fin 3) :
    let f := capStep nextX prevY
    f (f (f (f (.bottomX i)))) = .bottomX (nextX (prevY i)) := rfl

theorem opposite_cap_orders (next : Fin 3 → Fin 3)
    (period : ∀ i, next (next (next i)) = i)
    (orbit : ∀ i j, j = i ∨ j = next i ∨ j = next (next i))
    (p q : Port) : Walk (fun x y => capStep next next x = y) p q := by
  let E (a b : Port) := capStep next next a = b
  have step (v : Port) : Walk E v (capStep next next v) := .edge rfl
  have ret (i : Fin 3) : Walk E (.bottomX i) (.bottomX (next (next i))) :=
    .join (step (.bottomX i)) (.join (step (.bottomY i))
      (.join (step (.topY (next i))) (step (.topX (next i)))))
  have bottom (i j : Fin 3) : Walk E (.bottomX i) (.bottomX j) := by
    rcases orbit i j with rfl | rfl | rfl
    · exact .stay _
    · have h := ret (next i)
      rw [period i] at h
      exact .back h
    · exact ret i
  have allPorts (z : Port) : Walk E (.bottomX 0) z := by
    cases z with
    | bottomX i => exact bottom 0 i
    | bottomY i => exact .join (bottom 0 i) (step (.bottomX i))
    | topY i =>
      have h : Walk E (.bottomX 0) (.topY (next (next (next i)))) :=
        .join (bottom 0 (next (next i)))
          (.join (step (.bottomX (next (next i)))) (step (.bottomY (next (next i)))))
      simpa only [period i] using h
    | topX i =>
      have h : Walk E (.bottomX 0) (.topY (next (next (next i)))) :=
        .join (bottom 0 (next (next i)))
          (.join (step (.bottomX (next (next i)))) (step (.bottomY (next (next i)))))
      rw [period i] at h
      exact .join h (step (.topY i))
  exact .join (.back (allPorts p)) (allPorts q)

end Strip

namespace Switch

def darts {V : Type} : V → List V → V → List (V × V)
  | a, [], b => [(a, b)]
  | a, x :: p, b => (a, x) :: darts x p b

def turn {V : Type} (e : V × V) : V × V := (e.2, e.1)

def reversed {V : Type} (es : List (V × V)) := (es.map turn).reverse

def segment {V : Type} (a : V) (p : List V) (b : V) := a :: (p ++ [b])

theorem darts_append {V : Type} (a b c : V) (p q : List V) :
    darts a (p ++ b :: q) c = darts a p b ++ darts b q c := by
  induction p generalizing a with
  | nil => rfl
  | cons x p ih => simp only [List.cons_append, darts, ih]

theorem darts_reverse {V : Type} (a b : V) (p : List V) :
    darts b p.reverse a = reversed (darts a p b) := by
  induction p generalizing a with
  | nil => rfl
  | cons x p ih =>
    rw [List.reverse_cons, darts_append b x a p.reverse [], ih]
    simp [darts, reversed, turn]

private theorem twoBlocks {V : Type} (a b c d : V) (p q : List V) :
    darts a (p ++ b :: c :: (q ++ [d])) a =
      darts a p b ++ (b, c) :: (darts c q d ++ [(d, a)]) := by
  rw [darts_append a b a p (c :: (q ++ [d]))]
  change darts a p b ++ (b, c) :: darts c (q ++ [d]) a = _
  rw [darts_append c d a q []]
  rfl

/-- The lower surviving segment is read forwards and the upper one backwards. -/
theorem join_coherence {V : Type} (a b c d : V) (p q : List V)
    (e f : V × V) (lower : e ∈ darts b p a) (upper : turn f ∈ darts d q c) :
    let joined := darts b (p ++ a :: c :: (q.reverse ++ [d])) b
    e ∈ joined ∧ f ∈ joined := by
  dsimp only
  rw [twoBlocks, darts_reverse]
  have flipped : f ∈ reversed (darts d q c) := by
    obtain ⟨x, y⟩ := f
    exact List.mem_reverse.mpr (List.mem_map_of_mem (f := turn) upper)
  exact ⟨List.mem_append_left _ lower,
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ flipped))⟩

theorem splice_preserves_marks {V : Type} (e f cut : V × V)
    (pref suff replacement : List (V × V))
    (ec : e ≠ cut) (fc : f ≠ cut)
    (he : e ∈ pref ++ cut :: suff) (hf : f ∈ pref ++ cut :: suff) :
    e ∈ pref ++ replacement ++ suff ∧ f ∈ pref ++ replacement ++ suff := by
  simp only [List.mem_append, List.mem_cons] at *
  grind

private theorem dartAt {V : Type} (a z : V) (p : List V) (i : Nat)
    (hi : i < p.length + 1) :
    ((a :: p)[i]'(by simpa using hi),
      (p ++ [z])[i]'(by simpa using hi)) ∈ darts a p z := by
  induction p generalizing a i with
  | nil =>
    have e : i = 0 := by simpa using (show i = 0 by simp at hi; omega)
    subst i
    exact List.mem_cons_self ..
  | cons b p ih =>
    cases i with
    | zero => exact List.mem_cons_self ..
    | succ i =>
      have h : i < p.length + 1 := by simp at hi; omega
      exact List.mem_cons_of_mem _ (ih b i h)

private theorem hamiltonWord {n : Nat} (hn : 3 ≤ n) (a : Fin n) (p : List (Fin n))
    (allVertices : (a :: p).Perm (List.finRange n))
    (adj : Fin n → Fin n → Prop)
    (allowed : ∀ e ∈ darts a p a, adj e.1 e.2) :
    ∃ cyc, IsHamiltonCycle n adj cyc := by
  have len : (a :: p).length = n := allVertices.length_eq.trans List.length_finRange
  have plen : p.length + 1 = n := len
  have nd : (a :: p).Nodup := allVertices.nodup_iff.mpr (List.nodup_finRange n)
  let f (i : Fin n) : Fin n := (a :: p)[i.val]'(by rw [len]; exact i.isLt)
  have hbij : IsBijective f := by
    constructor
    · intro i j e
      exact Fin.ext (nd.eq_of_getElem_eq (len.symm ▸ i.isLt) (len.symm ▸ j.isLt) e)
    · intro v
      have mem := allVertices.mem_iff.mpr (List.mem_finRange v)
      obtain ⟨i, hi, hv⟩ := List.mem_iff_getElem.mp mem
      exact ⟨⟨i, len ▸ hi⟩, hv⟩
  refine ⟨f, hn, hbij, ?_⟩
  intro i
  have hi := i.isLt
  have h := dartAt a a p i.val (by omega)
  have next : f (cycNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn) i) =
      (p ++ [a])[i.val]'(by simp; omega) := by
    by_cases hlt : i.val < p.length
    · have hs : i.val + 1 < n := by omega
      simp only [f, cycNext, Nat.mod_eq_of_lt hs, List.getElem_cons_succ,
        List.getElem_append_left hlt]
    · have hs : i.val + 1 = n := by omega
      have hl : p.length ≤ i.val := by omega
      have e : i.val - p.length = 0 := by omega
      simp only [f, cycNext, hs, Nat.mod_self, List.getElem_cons_zero,
        List.getElem_append_right hl, e]
  rw [next]
  exact allowed _ h

def undirected {V : Type} (es : List (V × V)) (a b : V) : Prop :=
  (a, b) ∈ es ∨ (b, a) ∈ es

/-- Reversing the segment from `b` to `c` replaces `ab, cd` by `ac, bd`. -/
theorem coherent_finish {n : Nat} (hn : 3 ≤ n) (a b c d : Fin n)
    (p q : List (Fin n))
    (inventory : (segment b p c ++ segment d q a).Perm (List.finRange n)) :
    ∃ cyc, IsHamiltonCycle n
      (undirected (reversed (darts b p c) ++ (b, d) :: (darts d q a ++ [(a, c)])))
      cyc := by
  have rev : (segment b p c).reverse = segment c p.reverse b := by
    simp [segment, List.reverse_append]
  have perm : (segment c p.reverse b ++ segment d q a).Perm (List.finRange n) := by
    rw [← rev]
    exact ((List.reverse_perm _).append_right _).trans inventory
  apply hamiltonWord hn c (p.reverse ++ b :: d :: (q ++ [a]))
  · simpa [segment, List.append_assoc] using perm
  · intro e he
    rw [twoBlocks, darts_reverse] at he
    obtain ⟨x, y⟩ := e
    exact Or.inl he

end Switch

private theorem freshPoint {T : Type} {n : Nat} (f : Fin n → T)
    (hf : Function.Injective f) (bad : List T) (size : bad.length < n) :
    ∃ i, f i ∉ bad := by
  classical
  apply Classical.byContradiction
  intro no
  have nd : ((List.finRange n).map f).Nodup :=
    List.Pairwise.map f (fun _ _ ne e => ne (hf e)) (List.nodup_finRange n)
  have sub : (List.finRange n).map f ⊆ bad := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact Classical.byContradiction (fun h => no ⟨i, h⟩)
  have bound := nd.length_le_of_subset sub
  simp only [List.length_map, List.length_finRange] at bound
  omega

private theorem translate_eq (A : FinAbelianGroup) (x s y : Fin A.order) :
    A.add x s = y ↔ x = A.add y (A.neg s) := by
  constructor
  · rintro rfl
    rw [A.add_assoc, A.add_right_neg, A.add_zero]
  · rintro rfl
    rw [A.add_assoc, A.add_left_neg, A.add_zero]

theorem inside_strip_centre (A : FinAbelianGroup) {r : Nat} (hr : 9 ≤ r)
    (U : Fin r → Fin A.order) (inj : Function.Injective U) (b c : Fin A.order) :
    ∃ i, let v := U i
         let z := A.add b b
         (v ≠ A.zero ∧ v ≠ z) ∧
         (A.add v (A.neg c) ≠ A.zero ∧ A.add v (A.neg c) ≠ z) ∧
         (A.add v c ≠ A.zero ∧ A.add v c ≠ z) := by
  let z := A.add b b
  let bad := [A.zero, z, A.add A.zero c, A.add z c,
    A.add A.zero (A.neg c), A.add z (A.neg c)]
  obtain ⟨i, hi⟩ := freshPoint U inj bad (by change 6 < r; omega)
  refine ⟨i, ?_⟩
  change (U i ≠ A.zero ∧ U i ≠ z) ∧
    (A.add (U i) (A.neg c) ≠ A.zero ∧ A.add (U i) (A.neg c) ≠ z) ∧
    (A.add (U i) c ≠ A.zero ∧ A.add (U i) c ≠ z)
  simp only [ne_eq, translate_eq A, A.neg_neg]
  simp [bad] at hi
  grind

theorem nested_terminal_origin (A : FinAbelianGroup) {n : Nat} (size : 6 < n)
    (H : Fin n → Fin A.order) (inj : Function.Injective H)
    (b c f g₀ g₁ : Fin A.order) :
    ∃ i, let h := H i
         (h ≠ f ∧ A.add h c ≠ f) ∧
         (h ≠ g₀ ∧ A.add h b ≠ g₀) ∧
         (h ≠ g₁ ∧ A.add h b ≠ g₁) := by
  let bad := [f, A.add f (A.neg c), g₀, A.add g₀ (A.neg b),
    g₁, A.add g₁ (A.neg b)]
  obtain ⟨i, hi⟩ := freshPoint H inj bad (by exact size)
  refine ⟨i, ?_⟩
  dsimp only
  simp only [ne_eq, translate_eq A]
  simp [bad] at hi
  grind

theorem klein_strip_origin (A : FinAbelianGroup) {r : Nat} (hr : 5 ≤ r)
    (U : Fin r → Fin A.order) (inj : Function.Injective U) (b c : Fin A.order) :
    ∃ i, let z := A.add b b
         let w := A.add c c
         U i ≠ A.zero ∧ U i ≠ A.neg z ∧ U i ≠ A.neg w ∧
           U i ≠ A.neg (A.add z w) := by
  let bad := [A.zero, A.neg (A.add b b), A.neg (A.add c c),
    A.neg (A.add (A.add b b) (A.add c c))]
  obtain ⟨i, hi⟩ := freshPoint U inj bad (by change 4 < r; omega)
  exact ⟨i, by simpa [bad] using hi⟩

private theorem wrapOnce {x n : Nat} (lo : n ≤ x) (hi : x < n + n) :
    x % n = x - n := by
  rw [Nat.mod_eq_sub_mod lo, Nat.mod_eq_of_lt (show x - n < n by omega)]

def StrictlySeparates (n L step h : Nat) : Prop :=
  let k := (h + step) % n
  (0 < h ∧ h < L ∧ L < k ∧ k < n) ∨
  (0 < k ∧ k < L ∧ L < h ∧ h < n)

private theorem avoidNeighbours {n f x y : Nat} (hf : f < n)
    (_hx : x < n) (_hy : y < n) (gap : x + 1 < y) (back : y + 1 < x + n) :
    (x ≠ f ∧ x ≠ (f + 1) % n) ∨ (y ≠ f ∧ y ≠ (f + 1) % n) := by
  by_cases h : f + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have e : f + 1 = n := by omega
    rw [e, Nat.mod_self]
    omega

theorem separating_square_origin {r L M step f : Nat} (hr : 9 ≤ r)
    (lo : 2 ≤ L) (hi : L ≤ r) (ml : 3 ≤ M) (mr : M < r)
    (sign : step = M ∨ step = 2 * r - M) (hf : f < 2 * r) :
    ∃ h, h < 2 * r ∧ h ≠ f ∧ h ≠ (f + 1) % (2 * r) ∧
      StrictlySeparates (2 * r) L step h := by
  have pick {x y : Nat} (hx : x < 2 * r) (hy : y < 2 * r)
      (g : x + 1 < y) (b : y + 1 < x + 2 * r)
      (sx : StrictlySeparates (2 * r) L step x)
      (sy : StrictlySeparates (2 * r) L step y) :
      ∃ h, h < 2 * r ∧ h ≠ f ∧ h ≠ (f + 1) % (2 * r) ∧
        StrictlySeparates (2 * r) L step h := by
    rcases avoidNeighbours hf hx hy g b with h | h
    · exact ⟨x, hx, h.1, h.2, sx⟩
    · exact ⟨y, hy, h.1, h.2, sy⟩
  rcases sign with s | s
  · subst step
    apply pick (x := L - 1) (y := 2 * r + 1 - M) (by omega) (by omega)
      (by omega) (by omega)
    · unfold StrictlySeparates
      rw [Nat.mod_eq_of_lt (show L - 1 + M < 2 * r by omega)]
      exact Or.inl (by omega)
    · unfold StrictlySeparates
      rw [wrapOnce (show 2 * r ≤ 2 * r + 1 - M + M by omega) (by omega)]
      exact Or.inr (by omega)
  · subst step
    apply pick (x := 1) (y := L - 1 + M) (by omega) (by omega) (by omega) (by omega)
    · unfold StrictlySeparates
      rw [Nat.mod_eq_of_lt (show 1 + (2 * r - M) < 2 * r by omega)]
      exact Or.inl (by omega)
    · unfold StrictlySeparates
      rw [wrapOnce (show 2 * r ≤ L - 1 + M + (2 * r - M) by omega) (by omega)]
      exact Or.inr (by omega)

def cyclicOrder (a b c : Nat) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

theorem choose_opposite_marks {r δ : Nat} (hr : 9 ≤ r)
    (dl : 2 ≤ δ) (du : δ + 2 ≤ r) (bad : Nat → List Nat)
    (few : ∀ g, (bad g).length ≤ 3) :
    ∃ g p, g < r ∧ p < r ∧ p ∉ bad g ∧
      ((0 < g ∧ g < δ ∧ δ < p) ∨ (0 < p ∧ p < δ ∧ δ < g)) ∧
      (cyclicOrder p g 0 ↔ ¬ cyclicOrder p g δ) := by
  by_cases h : 2 * δ ≤ r
  · let f (i : Fin 4) := δ + 1 + i.val
    have inj : Function.Injective f := by
      intro i j e
      apply Fin.ext
      change δ + 1 + i.val = δ + 1 + j.val at e
      omega
    obtain ⟨i, hi⟩ := freshPoint f inj (bad 1) (by have := few 1; omega)
    have ii := i.isLt
    refine ⟨1, f i, by omega, ?_, hi, Or.inl ?_, ?_⟩ <;>
      dsimp [f, cyclicOrder] <;> omega
  · let f (i : Fin 4) := 1 + i.val
    have inj : Function.Injective f := by
      intro i j e
      apply Fin.ext
      change 1 + i.val = 1 + j.val at e
      omega
    obtain ⟨i, hi⟩ := freshPoint f inj (bad (δ + 1)) (by have := few (δ + 1); omega)
    have ii := i.isLt
    refine ⟨δ + 1, f i, by omega, ?_, hi, Or.inr ?_, ?_⟩ <;>
      dsimp [f, cyclicOrder] <;> omega

namespace OddLayer

inductive Label where
  | x (i : Nat)
  | y (j : Nat)
  deriving DecidableEq

def addB (r s : Nat) : Label → Label
  | .x i => .y i
  | .y j => .x ((j + s) % r)

def addC (r s P : Nat) : Label → Label
  | .x i => .y ((r + i + P - s) % r)
  | .y j => .x ((j + P) % r)

def offPath (s u P : Nat) : Label → Prop
  | .x i => i ≠ 0 ∧ i ≠ s ∧ i ≠ s + u
  | .y j => j ≠ 0 ∧ j ≠ P

def firstComponent (s u P : Nat) : Label → Prop
  | .x i => 0 < i ∧ i < s + u
  | .y j => 0 < j ∧ j < P

def keeps (cross : Label → Label) (origin tail : Label) : Prop :=
  tail ≠ origin ∧ tail ≠ cross origin

structure Placement (r s u P : Nat) (g finish low high : Label) : Prop where
  finish_eq : addC r s P g = finish
  origins :
    (addB r s low = g ∧ high = g) ∨ (low = g ∧ addB r s high = g)
  bottom_b : keeps (addC r s P) low (.x 0)
  bottom_c : keeps (addB r s) low (.x s)
  upper_bx : keeps (addC r s P) high (.x 0)
  upper_by : keeps (addC r s P) high (.y 0)
  upper_cx : keeps (addB r s) high (.x s)
  upper_cy : keeps (addB r s) high (.y P)
  free_start : offPath s u P g
  free_finish : offPath s u P finish
  opposite :
    (firstComponent s u P g ∧ ¬ firstComponent s u P finish) ∨
    (firstComponent s u P finish ∧ ¬ firstComponent s u P g)

private theorem ordinary {r s u P j k : Nat} (js : j < r) (ss : s < r)
    (j0 : j ≠ 0) (jp : j ≠ P) (jx : j ≠ s)
    (k0 : k ≠ 0) (ks : k ≠ s) (kl : k ≠ s + u)
    (index : (j + P) % r = k)
    (side : ((0 < j ∧ j < P) ∧ ¬ (0 < k ∧ k < s + u)) ∨
      ((0 < k ∧ k < s + u) ∧ ¬ (0 < j ∧ j < P))) :
    Placement r s u P (.y j) (.x k) (.x j) (.y j) := by
  have moved : (j + s) % r ≠ s := by
    by_cases h : j + s < r
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [wrapOnce (by omega : r ≤ j + s) (by omega)]
      omega
  refine ⟨congrArg Label.x index, Or.inl ⟨rfl, rfl⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, side⟩ <;>
    simp [keeps, addB, addC, offPath, index] <;> omega

theorem lower_offset {r s u P : Nat} (hr : 10 ≤ r) (hs : 2 ≤ s) (hu : 2 ≤ u)
    (sb : 2 * s < r) (ub : 2 * u < r) (eq : 2 * P = s + u) :
    Placement r s u P (.y (r + 1 - P)) (.x 1) (.x (r + 1 - P)) (.y (r + 1 - P)) := by
  have idx : (r + 1 - P + P) % r = 1 := by
    rw [wrapOnce (show r ≤ r + 1 - P + P by omega) (by omega)]
    omega
  apply ordinary (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) idx
  omega

theorem upper_offset {r s u P : Nat} (hr : 10 ≤ r) (hs : 2 ≤ s) (hu : 2 ≤ u)
    (sb : 2 * s < r) (_ub : 2 * u < r)
    (eq : 2 * P = r + s + u) (short : P + 1 < r) :
    Placement r s u P (.y 1) (.x (P + 1)) (.x 1) (.y 1) := by
  have idx : (1 + P) % r = P + 1 := by
    rw [Nat.mod_eq_of_lt (show 1 + P < r by omega)]
    omega
  apply ordinary (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) idx
  omega

theorem reversed_endpoint {r s u P : Nat} (hr : 10 ≤ r) (hs : 2 ≤ s) (hu : 2 ≤ u)
    (sb : 2 * s < r) (ub : 2 * u < r)
    (eq : 2 * P = r + s + u) (endEq : P + 1 = r) :
    Placement r s u P (.x P) (.y u) (.x P) (.y (P - s)) := by
  have i₀ : (r + P + P - s) % r = u := by
    rw [show r + P + P - s = u + r + r by omega,
      Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (show u < r by omega)]
  have i₁ : (P - s + s) % r = P := by
    rw [show P - s + s = P by omega, Nat.mod_eq_of_lt (show P < r by omega)]
  have i₂ : (P - s + P) % r = u := by
    rw [show P - s + P = u + r by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show u < r by omega)]
  refine ⟨congrArg Label.y i₀, Or.inr ⟨rfl, congrArg Label.x i₁⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [keeps, addB, addC, offPath, firstComponent, i₀, i₁, i₂] <;> omega

theorem placements_exhaustive {r s u P : Nat} (hr : 10 ≤ r)
    (hs : 2 ≤ s) (hu : 2 ≤ u) (sb : 2 * s < r) (ub : 2 * u < r)
    (hp : P < r) (relation : (2 * P) % r = s + u) :
    ∃ g e h₀ h₁, Placement r s u P g e h₀ h₁ := by
  by_cases lo : 2 * P < r
  · rw [Nat.mod_eq_of_lt lo] at relation
    exact ⟨_, _, _, _, lower_offset hr hs hu sb ub relation⟩
  · rw [wrapOnce (by omega : r ≤ 2 * P) (by omega)] at relation
    have eq : 2 * P = r + s + u := by omega
    by_cases short : P + 1 < r
    · exact ⟨_, _, _, _, upper_offset hr hs hu sb ub eq short⟩
    · exact ⟨_, _, _, _, reversed_endpoint hr hs hu sb ub eq (by omega)⟩

end OddLayer
end ZeroInv
end AlspachSixReg
