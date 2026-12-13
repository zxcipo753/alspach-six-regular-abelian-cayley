import AlspachSixReg.SpecGate
import AlspachSixReg.TwistedBundle
import AlspachSixReg.SixInvolutions
import AlspachSixReg.FourInvolutions
import AlspachSixReg.TwoInvolutions
import AlspachSixReg.SmallFibres
import AlspachSixReg.CirculantsAndThreeSheet

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AlspachSixReg

/-- The 5 classical published theorems (1989–2014) imported as explicit hypotheses:
    1. Bermond–Favaron–Mahéo (1989): 4-regular connected abelian Cayley graphs (2 non-involution pairs).
    2. Westlund–Liu–Kreher (2009): 6-regular connected odd-order abelian Cayley graphs.
    3. Dean (2006): 6-regular connected abelian Cayley graphs with a single generating element.
    4. Westlund (2012): 6-regular connected involution-free abelian Cayley graphs with an index-2 generator whose complement generates the group.
    5. Westlund (2014): 6-regular connected even-order involution-free abelian Cayley graphs with a generator of index `≥ 4` whose subgroup misses the doubles of the other generators. -/
structure ClassicalAlspachBaselines : Prop where
  bfm89 : BFM89Hypothesis
  wlk09 : ∀ (A : FinAbelianGroup) (S : SixRegCayley A),
    SectionFour.InvFree S → A.order % 2 = 1 → HasThreeHamiltonDecomp A S
  dean06 : ∀ (A : FinAbelianGroup) (S : SixRegCayley A) (s : SectionFour.Vertex A),
    SectionFour.InvFree S → SectionFour.Generator S s →
    (∀ x, SectionFour.InDirection A s x) → HasThreeHamiltonDecomp A S
  westlund12 : ∀ (A : FinAbelianGroup) (S : SixRegCayley A) (s : SectionFour.Vertex A),
    SectionFour.InvFree S → SectionFour.Generator S s →
    SectionFour.DirectionIndex A s 2 → (∀ x, ComplementMember A S s x) →
    HasThreeHamiltonDecomp A S
  westlund14 : ∀ (A : FinAbelianGroup) (S : SixRegCayley A) (s : SectionFour.Vertex A) (h : Nat),
    SectionFour.InvFree S → A.order % 2 = 0 → SectionFour.Generator S s →
    SectionFour.DirectionIndex A s h → 4 ≤ h →
    (∀ u, SectionFour.Generator S u → u ≠ s → u ≠ A.neg s →
      ¬ SectionFour.InDirection A s (A.add u u)) →
    HasThreeHamiltonDecomp A S

/-- Automatically discharges `SmallQuarticFibreHypothesis` using `theorem2_small_quartic_fibres`. -/
theorem ClassicalAlspachBaselines.toInvFreeBaselines (C : ClassicalAlspachBaselines) :
    ClassicalInvFreeBaselines :=
  { smallQuarticFibre := theorem2_small_quartic_fibres
    wlk09 := C.wlk09
    dean06 := C.dean06
    westlund12 := C.westlund12
    westlund14 := C.westlund14 }

private theorem fin6_distinct_pair_count (p : Fin 6 → Fin 6) (hp : ∀ i, p (p i) = i) :
    (∀ i, p i = i) ∨
    (∃ i₁ i₂ : Fin 6, i₁ ≠ i₂ ∧ p i₁ ≠ i₁ ∧ p i₂ ≠ i₂ ∧ ∀ j, j ≠ i₁ → j ≠ i₂ → p j = j) ∨
    (∃ i₁ i₂ : Fin 6, i₁ ≠ i₂ ∧ p i₁ = i₁ ∧ p i₂ = i₂ ∧ ∀ j, j ≠ i₁ → j ≠ i₂ → p j ≠ j) ∨
    (∀ i, p i ≠ i) := by
  classical
  let nonfix : List (Fin 6) := (List.finRange 6).filter (fun i => decide (p i ≠ i))
  have hmem : ∀ i : Fin 6, i ∈ nonfix ↔ p i ≠ i := by
    intro i; simp [nonfix, List.mem_filter, List.mem_finRange]
  have hnd : nonfix.Nodup := (List.nodup_finRange 6).filter _
  -- Non-fixed points pair up under the involution `p`, so `nonfix.length` is even (0, 2, 4, or 6)!
  have heven : nonfix.length % 2 = 0 := by
    have hpair : ∀ (L : List (Fin 6)), L.Nodup → (∀ x, x ∈ L → p x ≠ x ∧ p x ∈ L) → L.length % 2 = 0 := by
      intro L
      induction hlen : L.length using Nat.strongRecOn generalizing L with
      | ind n ih =>
        intro hndL hcl
        cases L with
        | nil => simp only [List.length_nil] at hlen; subst hlen; rfl
        | cons a rest =>
          have ha_mem : a ∈ a :: rest := List.mem_cons_self
          obtain ⟨ha_ne, hpa_mem⟩ := hcl a ha_mem
          have hpa_rest : p a ∈ rest := by
            rcases List.mem_cons.mp hpa_mem with h | h
            · exact False.elim (ha_ne h)
            · exact h
          let L' := rest.filter (fun x => decide (x ≠ p a))
          have hnd_rest : rest.Nodup := (List.nodup_cons.mp hndL).2
          have ha_not_rest : a ∉ rest := (List.nodup_cons.mp hndL).1
          have hndL' : L'.Nodup := hnd_rest.filter _
          have hlen_L' : L'.length + 1 = rest.length := by
            have h1 : (p a :: L').Nodup := by
              apply List.nodup_cons.mpr
              exact ⟨by simp [L', List.mem_filter], hndL'⟩
            have hsub1 : p a :: L' ⊆ rest := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hpa_rest
              · exact (List.mem_filter.mp hx').1
            have hsub2 : rest ⊆ p a :: L' := by
              intro x hx
              by_cases hxpa : x = p a
              · exact List.mem_cons.mpr (Or.inl hxpa)
              · exact List.mem_cons.mpr (Or.inr (List.mem_filter.mpr ⟨hx, decide_eq_true hxpa⟩))
            have ha1 := h1.length_le_of_subset hsub1
            have ha2 := hnd_rest.length_le_of_subset hsub2
            simp only [List.length_cons] at ha1 ha2
            omega
          have hcl' : ∀ x, x ∈ L' → p x ≠ x ∧ p x ∈ L' := by
            intro x hx
            obtain ⟨hx_rest, hx_ne_pa⟩ := List.mem_filter.mp hx
            have hx_ne_pa' : x ≠ p a := of_decide_eq_true hx_ne_pa
            obtain ⟨hpx_ne, hpx_in⟩ := hcl x (List.mem_cons_of_mem a hx_rest)
            refine ⟨hpx_ne, List.mem_filter.mpr ⟨?_, decide_eq_true ?_⟩⟩
            · rcases List.mem_cons.mp hpx_in with h | h
              · exact False.elim (hx_ne_pa' (by rw [← hp x, h]))
              · exact h
            · intro h
              have : x = a := by rw [← hp x, h, hp a]
              exact ha_not_rest (this ▸ hx_rest)
          have hlt : L'.length < n := by simp only [List.length_cons] at hlen; omega
          have hrec := ih L'.length hlt L' rfl hndL' hcl'
          simp only [List.length_cons] at hlen ⊢
          omega
    apply hpair nonfix hnd
    intro x hx
    have hne := (hmem x).mp hx
    refine ⟨hne, (hmem (p x)).mpr ?_⟩
    intro h
    exact hne ((hp x).symm.trans h).symm
  have hle6 : nonfix.length ≤ 6 := by
    have := hnd.length_le_of_subset (l₂ := List.finRange 6) (fun _ _ => List.mem_finRange _)
    simpa using this
  have hcases : nonfix.length = 0 ∨ nonfix.length = 2 ∨ nonfix.length = 4 ∨ nonfix.length = 6 := by omega
  rcases hcases with h0 | h2 | h4 | h6
  · left
    intro i
    apply Classical.byContradiction
    intro hne
    have hmi : i ∈ nonfix := (hmem i).mpr hne
    cases hnf : nonfix with
    | nil => rw [hnf] at hmi; simp at hmi
    | cons _ _ => rw [hnf] at h0; simp at h0
  · right; left
    cases hnf : nonfix with
    | nil => rw [hnf] at h2; simp at h2
    | cons a rest =>
      cases rest with
      | nil => rw [hnf] at h2; simp at h2
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => rw [hnf] at h2; simp at h2
        | nil =>
          rw [hnf] at hnd hmem
          have hab : a ≠ b := by
            have := (List.nodup_cons.mp hnd).1
            intro heq; subst heq; exact this List.mem_cons_self
          refine ⟨a, b, hab, (hmem a).mp List.mem_cons_self,
            (hmem b).mp (List.mem_cons_of_mem a List.mem_cons_self), ?_⟩
          intro j hja hjb
          apply Classical.byContradiction
          intro hne
          have hmj := (hmem j).mpr hne
          simp [hja, hjb] at hmj
  · right; right; left
    let fix : List (Fin 6) := (List.finRange 6).filter (fun i => decide (p i = i))
    have hmemF : ∀ i : Fin 6, i ∈ fix ↔ p i = i := by
      intro i; simp [fix, List.mem_filter, List.mem_finRange]
    have hndF : fix.Nodup := (List.nodup_finRange 6).filter _
    have hsum : nonfix.length + fix.length = 6 := by
      have hdisj : ∀ x, x ∈ nonfix → x ∉ fix := fun x hx hf => (hmem x).mp hx ((hmemF x).mp hf)
      have hnd_app : (nonfix ++ fix).Nodup := List.nodup_append.mpr ⟨hnd, hndF, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
      have hsub1 : nonfix ++ fix ⊆ List.finRange 6 := fun _ _ => List.mem_finRange _
      have hsub2 : List.finRange 6 ⊆ nonfix ++ fix := by
        intro x _
        by_cases h : p x = x
        · exact List.mem_append_right _ ((hmemF x).mpr h)
        · exact List.mem_append_left _ ((hmem x).mpr h)
      have h1 := hnd_app.length_le_of_subset hsub1
      have h2 := (List.nodup_finRange 6).length_le_of_subset hsub2
      simp only [List.length_append, List.length_finRange] at h1 h2
      omega
    have hf2 : fix.length = 2 := by omega
    cases hfx : fix with
    | nil => rw [hfx] at hf2; simp at hf2
    | cons a rest =>
      cases rest with
      | nil => rw [hfx] at hf2; simp at hf2
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => rw [hfx] at hf2; simp at hf2
        | nil =>
          rw [hfx] at hndF hmemF
          have hab : a ≠ b := by
            have := (List.nodup_cons.mp hndF).1
            intro heq; subst heq; exact this List.mem_cons_self
          refine ⟨a, b, hab, (hmemF a).mp List.mem_cons_self,
            (hmemF b).mp (List.mem_cons_of_mem a List.mem_cons_self), ?_⟩
          intro j hja hjb hfix
          have hmj := (hmemF j).mpr hfix
          simp [hja, hjb] at hmj
  · right; right; right
    intro i
    have hsub : List.finRange 6 ⊆ nonfix := by
      intro x _
      apply Classical.byContradiction
      intro hnot
      have hndc : (x :: nonfix).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
      have hsubc : x :: nonfix ⊆ List.finRange 6 := fun _ _ => List.mem_finRange _
      have hle := hndc.length_le_of_subset hsubc
      simp only [List.length_cons, List.length_finRange, h6] at hle
      omega
    exact (hmem i).mp (hsub (List.mem_finRange i))

/-- Every 6-regular abelian Cayley graph presentation has `k ∈ {6, 4, 2, 0}` involutions. -/
theorem involution_count_split (A : FinAbelianGroup) (S : SixRegCayley A) :
    (∀ i : Fin 6, A.IsInvolution (S.gens i)) ∨
    (∃ i₁ i₂ : Fin 6, i₁ ≠ i₂ ∧ ¬ A.IsInvolution (S.gens i₁) ∧ ¬ A.IsInvolution (S.gens i₂) ∧
      ∀ j : Fin 6, j ≠ i₁ → j ≠ i₂ → A.IsInvolution (S.gens j)) ∨
    (∃ i₁ i₂ : Fin 6, i₁ ≠ i₂ ∧ A.IsInvolution (S.gens i₁) ∧ A.IsInvolution (S.gens i₂) ∧
      ∀ j : Fin 6, j ≠ i₁ → j ≠ i₂ → ¬ A.IsInvolution (S.gens j)) ∨
    (∀ i : Fin 6, ¬ A.IsInvolution (S.gens i)) := by
  classical
  let p : Fin 6 → Fin 6 := fun i => Classical.choose (S.gens_neg_closed i)
  have hp_spec : ∀ i : Fin 6, A.neg (S.gens i) = S.gens (p i) := fun i =>
    Classical.choose_spec (S.gens_neg_closed i)
  have hp_inv : ∀ i : Fin 6, p (p i) = i := fun i => by
    apply S.gens_inj
    rw [← hp_spec (p i), ← hp_spec i, A.neg_neg]
  have hfix_iff : ∀ i : Fin 6, p i = i ↔ A.IsInvolution (S.gens i) := fun i => by
    rw [A.isInvolution_iff_neg]
    constructor
    · intro h; exact ⟨S.gens_ne_zero i, (hp_spec i).trans (congrArg S.gens h)⟩
    · intro ⟨_, hneg⟩; exact S.gens_inj ((hp_spec i).symm.trans hneg)
  rcases fin6_distinct_pair_count p hp_inv with h6 | ⟨a, b, hab, ha, hb, hrest⟩ | ⟨a, b, hab, ha, hb, hrest⟩ | h0
  · exact Or.inl (fun i => (hfix_iff i).mp (h6 i))
  · exact Or.inr (Or.inl ⟨a, b, hab, fun h => ha ((hfix_iff a).mpr h), fun h => hb ((hfix_iff b).mpr h),
      fun j hj1 hj2 => (hfix_iff j).mp (hrest j hj1 hj2)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, b, hab, (hfix_iff a).mp ha, (hfix_iff b).mp hb,
      fun j hj1 hj2 h => hrest j hj1 hj2 ((hfix_iff j).mpr h)⟩))
  · exact Or.inr (Or.inr (Or.inr (fun i h => h0 i ((hfix_iff i).mpr h))))

/-- Complete unconditional closure of ALL 6-regular abelian Cayley graphs containing at least one involution (`k ∈ {6, 4, 2}`), depending ONLY on classical `BFM89Hypothesis`! -/
theorem alspach_all_with_involutions (C : ClassicalAlspachBaselines)
    (A : FinAbelianGroup) (S : SixRegCayley A)
    (hasInv : ∃ i : Fin 6, A.IsInvolution (S.gens i)) :
    HasThreeHamiltonDecomp A S := by
  rcases involution_count_split A S with h6 | h4 | h2 | h0
  · exact prop4_six_involutions A S h6
  · exact cor4_four_involutions A S h4
  · exact theorem_two_involutions C.bfm89 theorem2_small_quartic_fibres A S h2
  · obtain ⟨i, hi⟩ := hasInv
    exact False.elim (h0 i hi)

end AlspachSixReg
