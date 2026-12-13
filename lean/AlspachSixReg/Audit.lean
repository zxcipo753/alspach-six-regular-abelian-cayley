import AlspachSixReg.BundleSeeds
import AlspachSixReg.CirculantsAndThreeSheet
import AlspachSixReg.FastMirrorCheck
import AlspachSixReg.FourInvCerts
import AlspachSixReg.FourInvOrbits
import AlspachSixReg.FourInvolutions
import AlspachSixReg.InvolutionSplit
import AlspachSixReg.MirrorExtension
import AlspachSixReg.NoncyclicZeroInv
import AlspachSixReg.Reflection
import AlspachSixReg.Section4DoubledTriangle
import AlspachSixReg.Section4FourSheet
import AlspachSixReg.Section4GcdThree
import AlspachSixReg.Section4GcdTwo
import AlspachSixReg.Section4ThreeSheet
import AlspachSixReg.SixInvCerts
import AlspachSixReg.SixInvolutions
import AlspachSixReg.SmallFibreDispatch
import AlspachSixReg.SmallFibreDispatch0
import AlspachSixReg.SmallFibreDispatch1
import AlspachSixReg.SmallFibreDispatch2
import AlspachSixReg.SmallFibreDispatch3
import AlspachSixReg.SmallFibreDispatchCore
import AlspachSixReg.SmallFibreHelper
import AlspachSixReg.SmallFibreSeeds0
import AlspachSixReg.SmallFibreSeeds1
import AlspachSixReg.SmallFibreSeeds2
import AlspachSixReg.SmallFibreSeeds3
import AlspachSixReg.SmallFibreSeeds4
import AlspachSixReg.SmallFibreSeeds5
import AlspachSixReg.SmallFibreSeeds6
import AlspachSixReg.SmallFibreSeeds7
import AlspachSixReg.SmallFibres
import AlspachSixReg.SmallGroupClassify
import AlspachSixReg.SmallOrderCerts
import AlspachSixReg.SpecGate
import AlspachSixReg.TwistedBundle
import AlspachSixReg.TwistedBundleInsert
import AlspachSixReg.TwistedBundleSwap
import AlspachSixReg.TwoInvolutions
import AlspachSixReg.ZeroInvClosure
import AlspachSixReg.ZeroInvCyclic2Inside
import AlspachSixReg.ZeroInvKlein
import AlspachSixReg.ZeroInvKleinClose
import AlspachSixReg.ZeroInvMain
import AlspachSixReg.ZeroInvStripBridge
import AlspachSixReg.ZeroInvSubcase1a
import AlspachSixReg.ZeroInvSubcase1b

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AlspachSixReg.Audit

theorem spec_gate_rfl_1 (A : FinAbelianGroup) (S : SixRegCayley A) :
    HasThreeHamiltonDecomp A S =
      Nonempty (SimpleThreeDecomp A.order (fun u v => ∃ i : Fin 6, A.add u (S.gens i) = v)) := rfl

theorem spec_gate_rfl_2 (A : FinAbelianGroup) (x : Fin A.order) :
    A.IsInvolution x = (x ≠ A.zero ∧ A.add x x = A.zero) := rfl

/-- Read the actual type of a constructor or theorem, including all its parameters. -/
private def declaredType.{u} {α : Sort u} (_ : α) : Sort u := α

theorem spec_gate_group :
    declaredType (@FinAbelianGroup.mk) =
    (∀ (n : Nat), 0 < n → ∀ (z : Fin n) (add : Fin n → Fin n → Fin n) (neg : Fin n → Fin n),
      (∀ x y t, add (add x y) t = add x (add y t)) →
      (∀ x y, add x y = add y x) → (∀ x, add z x = x) →
      (∀ x, add (neg x) x = z) → FinAbelianGroup) := rfl

theorem spec_gate_cayley :
    declaredType (@SixRegCayley.mk) =
    (∀ (A : FinAbelianGroup) (g : Fin 6 → Fin A.order),
      (∀ i, g i ≠ A.zero) → Function.Injective g →
      (∀ i, ∃ j, A.neg (g i) = g j) →
      (∀ x y, CayleyReach A g x y) → SixRegCayley A) := rfl

theorem spec_gate_baselines :
    declaredType (@ClassicalAlspachBaselines.mk) =
    (BFM89Hypothesis →
      (∀ (A : FinAbelianGroup) (S : SixRegCayley A),
        SectionFour.InvFree S → A.order % 2 = 1 → HasThreeHamiltonDecomp A S) →
      (∀ (A : FinAbelianGroup) (S : SixRegCayley A) (s : Fin A.order),
        SectionFour.InvFree S → SectionFour.Generator S s →
        (∀ x, SectionFour.InDirection A s x) → HasThreeHamiltonDecomp A S) →
      (∀ (A : FinAbelianGroup) (S : SixRegCayley A) (s : Fin A.order),
        SectionFour.InvFree S → SectionFour.Generator S s → SectionFour.DirectionIndex A s 2 →
        (∀ x, ComplementMember A S s x) → HasThreeHamiltonDecomp A S) →
      (∀ (A : FinAbelianGroup) (S : SixRegCayley A) (s : Fin A.order) (h : Nat),
        SectionFour.InvFree S → A.order % 2 = 0 → SectionFour.Generator S s →
        SectionFour.DirectionIndex A s h → 4 ≤ h →
        (∀ u, SectionFour.Generator S u → u ≠ s → u ≠ A.neg s →
          ¬ SectionFour.InDirection A s (A.add u u)) → HasThreeHamiltonDecomp A S) →
      ClassicalAlspachBaselines) := rfl

theorem spec_gate_main_theorem :
    declaredType (@alspach_six_regular_abelian_cayley) =
    (ClassicalAlspachBaselines → ∀ (A : FinAbelianGroup) (S : SixRegCayley A),
      Nonempty (SimpleThreeDecomp A.order
        (fun u v => ∃ i : Fin 6, A.add u (S.gens i) = v))) := rfl

theorem verified_bundle :
    (∀ (A : FinAbelianGroup) (S : SixRegCayley A),
      (∀ i : Fin 6, A.IsInvolution (S.gens i)) → HasThreeHamiltonDecomp A S) ∧
    (∀ (A : FinAbelianGroup) (S : SixRegCayley A),
      (∃ i j : Fin 6, i ≠ j ∧ ¬ A.IsInvolution (S.gens i) ∧ ¬ A.IsInvolution (S.gens j) ∧
        ∀ k : Fin 6, k ≠ i → k ≠ j → A.IsInvolution (S.gens k)) → HasThreeHamiltonDecomp A S) ∧
    SmallQuarticFibreHypothesis ∧
    (BFM89Hypothesis → ∀ (A : FinAbelianGroup) (S : SixRegCayley A),
      (∃ i j : Fin 6, i ≠ j ∧ A.IsInvolution (S.gens i) ∧ A.IsInvolution (S.gens j) ∧
        ∀ k : Fin 6, k ≠ i → k ≠ j → ¬ A.IsInvolution (S.gens k)) → HasThreeHamiltonDecomp A S) ∧
    (ClassicalAlspachBaselines → ∀ (A : FinAbelianGroup) (S : SixRegCayley A),
      ZeroInv.CyclicGroup A → HasThreeHamiltonDecomp A S) ∧
    (ClassicalAlspachBaselines → ∀ (A : FinAbelianGroup) (S : SixRegCayley A),
      (∀ i : Fin 6, ¬ A.IsInvolution (S.gens i)) → HasThreeHamiltonDecomp A S) ∧
    (ClassicalAlspachBaselines → ∀ (A : FinAbelianGroup) (S : SixRegCayley A),
      HasThreeHamiltonDecomp A S) :=
  ⟨prop4_six_involutions, cor4_four_involutions, theorem2_small_quartic_fibres,
    fun h => theorem_two_involutions h theorem2_small_quartic_fibres,
    section4_circulants, theorem_zero_involutions, alspach_six_regular_abelian_cayley⟩

end AlspachSixReg.Audit

#print axioms AlspachSixReg.spec_gate_rfl_1
#print axioms AlspachSixReg.spec_gate_rfl_2
#print axioms AlspachSixReg.prop4_six_involutions
#print axioms AlspachSixReg.cor4_four_involutions
#print axioms AlspachSixReg.fgraph_all
#print axioms AlspachSixReg.lemma_twisted_c4_bundle
#print axioms AlspachSixReg.theorem2_small_quartic_fibres
#print axioms AlspachSixReg.theorem_two_involutions
#print axioms AlspachSixReg.involution_count_split
#print axioms AlspachSixReg.alspach_all_with_involutions
#print axioms AlspachSixReg.section4_doubled_triangle
#print axioms AlspachSixReg.section4_circulant_gcd2
#print axioms AlspachSixReg.section4_circulant_gcd3
#print axioms AlspachSixReg.section4_circulants_of_gcd2_gcd3
#print axioms AlspachSixReg.section4_circulants
#print axioms AlspachSixReg.build_zero_inv_baselines_of_circulants
#print axioms AlspachSixReg.ZeroInv.residual_quotients
#print axioms AlspachSixReg.resolve_klein_quotient
#print axioms AlspachSixReg.ZeroInvCyclic2Inside.resolve_cyclic2_inside
#print axioms AlspachSixReg.ZeroInvCyclic2Inside.resolve_cyclic4_quotient
#print axioms AlspachSixReg.ZeroInvSubcase1a.resolve_subcase_1a
#print axioms AlspachSixReg.ZeroInvSubcase1a.resolve_cyclic2_outside_of_1b
#print axioms AlspachSixReg.ZeroInvSubcase1b.resolve_subcase_1b
#print axioms AlspachSixReg.theorem_zero_involutions
#print axioms AlspachSixReg.alspach_six_regular_abelian_cayley
#print axioms AlspachSixReg.Audit.spec_gate_rfl_1
#print axioms AlspachSixReg.Audit.spec_gate_rfl_2
#print axioms AlspachSixReg.Audit.spec_gate_group
#print axioms AlspachSixReg.Audit.spec_gate_cayley
#print axioms AlspachSixReg.Audit.spec_gate_baselines
#print axioms AlspachSixReg.Audit.spec_gate_main_theorem
#print axioms AlspachSixReg.Audit.verified_bundle
