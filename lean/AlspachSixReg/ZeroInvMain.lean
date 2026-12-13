import AlspachSixReg.InvolutionSplit
import AlspachSixReg.Section4GcdTwo
import AlspachSixReg.Section4GcdThree
import AlspachSixReg.Section4FourSheet
import AlspachSixReg.ZeroInvKleinClose
import AlspachSixReg.ZeroInvSubcase1b

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AlspachSixReg

theorem section4_circulants (C : ClassicalAlspachBaselines)
    (A : FinAbelianGroup) (S : SixRegCayley A) (h : ZeroInv.CyclicGroup A) :
    HasThreeHamiltonDecomp A S :=
  let B := C.toInvFreeBaselines
  section4_circulants_of_gcd2_gcd3 B (section4_circulant_gcd2 B)
    (section4_circulant_gcd3 B (section4_circulant_gcd2 B)) A S h

open ZeroInv

theorem theorem_zero_involutions (C : ClassicalAlspachBaselines)
    (A : FinAbelianGroup) (S : SixRegCayley A)
    (h0 : ∀ i : Fin 6, ¬ A.IsInvolution (S.gens i)) :
    HasThreeHamiltonDecomp A S := by
  classical
  have B := build_zero_inv_baselines_of_circulants C.toInvFreeBaselines (section4_circulants C)
  rcases baseline_or_residual B A S h0 with doneH | ⟨D, cont, a, c, b, ac, ab, cb, shape⟩
  · exact doneH
  have outside := ZeroInvSubcase1a.resolve_cyclic2_outside_of_1b B
    (ZeroInvSubcase1b.resolve_subcase_1b B)
  let Q := quotient A (D.dir a)
  change QuotientShape Q.B (Q.proj (D.dir c)) (Q.proj (D.dir b)) at shape
  cases shape with
  | cyclicTwo K =>
    have idx : Q.B.order = 2 := (tbFinSize K.elem K.bijective).symm
    by_cases hb : CyclicMember A (D.dir a) (D.dir b)
    · by_cases hc : CyclicMember A (D.dir a) (D.dir c)
      · apply B.circulants A S
        refine ⟨D.dir a, fun x => ?_⟩
        have gen (r : Fin 6) : CyclicMember A (D.dir a) (S.gens r) := by
          obtain ⟨i, hi⟩ := D.cover r
          have h : CyclicMember A (D.dir a) (D.dir i) := by
            rcases ZeroInvCyclic2Inside.exhaust a b c i ab ac cb.symm with rfl | rfl | rfl
            · exact .generator
            · exact hb
            · exact hc
          rcases hi with e | e
          · exact e.symm ▸ h
          · rw [e]; exact .minus h
        have grow {u v} (p : CayleyReach A S.gens u v) :
            CyclicMember A (D.dir a) u → CyclicMember A (D.dir a) v := by
          induction p with
          | refl => exact id
          | step _ e ih =>
            obtain ⟨r, rfl⟩ := e
            exact fun h => .plus (ih h) (gen r)
        exact grow (S.connected A.zero x) .zero
      · exact ZeroInvCyclic2Inside.resolve_cyclic2_inside B A S D a c b ac ab cb idx hb hc cont
    by_cases hc : CyclicMember A (D.dir a) (D.dir c)
    · exact ZeroInvCyclic2Inside.resolve_cyclic2_inside B A S D a b c ab ac cb.symm idx hc hb cont
    exact outside A S D a b c ab ac cb.symm idx hb hc cont
  | cyclicFour K hc hb =>
    exact ZeroInvCyclic2Inside.resolve_cyclic4_quotient B outside A S D a b c ab ac cb.symm
      cont Q K hb.symm hc.symm
  | klein K hc hb =>
    exact resolve_klein_quotient B (ZeroInvCyclic2Inside.resolve_cyclic2_inside B)
      A S D a b c ab ac cb.symm cont Q K hb.symm hc.symm

theorem alspach_six_regular_abelian_cayley (C : ClassicalAlspachBaselines)
    (A : FinAbelianGroup) (S : SixRegCayley A) : HasThreeHamiltonDecomp A S := by
  rcases involution_count_split A S with h6 | h4 | h2 | h0
  · exact prop4_six_involutions A S h6
  · exact cor4_four_involutions A S h4
  · exact theorem_two_involutions C.bfm89 theorem2_small_quartic_fibres A S h2
  · exact theorem_zero_involutions C A S h0

end AlspachSixReg
