import AlspachSixReg.SpecGate
import AlspachSixReg.Reflection
import AlspachSixReg.BundleSeeds
import AlspachSixReg.TwistedBundle
import AlspachSixReg.TwistedBundleSwap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace AlspachSixReg

/-! ### Part 1: Shift Maps and Partition of Vertices/Edges of `FGraphAlg (k + 2) l p q` -/

private def shiftFibre (k l : Nat) (a : Fin k) (f : Fin (k + l)) : Fin (k + 2 + l) :=
  if h : f.val < 2 + a.val then ⟨f.val, by have := f.isLt; omega⟩
  else ⟨f.val + 2, by have := f.isLt; omega⟩

private theorem shiftFibre_val (k l : Nat) (a : Fin k) (f : Fin (k + l)) :
    (shiftFibre k l a f).val = if f.val < 2 + a.val then f.val else f.val + 2 := by
  unfold shiftFibre
  by_cases h : f.val < 2 + a.val <;> simp only [h, ↓reduceDIte, ↓reduceIte]

private theorem shiftFibre_inj (k l : Nat) (a : Fin k) : Function.Injective (shiftFibre k l a) := by
  intro f g hfg
  have h := congrArg Fin.val hfg
  rw [shiftFibre_val, shiftFibre_val] at h
  apply Fin.ext
  split at h <;> split at h <;> omega

private theorem shiftFibre_ne_new (k l : Nat) (a : Fin k) (f : Fin (k + l)) :
    (shiftFibre k l a f).val ≠ 2 + a.val ∧ (shiftFibre k l a f).val ≠ 3 + a.val := by
  rw [shiftFibre_val]
  split <;> omega

private theorem shiftFibre_ge_two (k l : Nat) (a : Fin k) (f : Fin (k + l)) (hf : 2 ≤ f.val) :
    2 ≤ (shiftFibre k l a f).val := by
  rw [shiftFibre_val]
  split <;> omega

private def shiftVert (k l : Nat) (a : Fin k) (v : Fin (4 * (k + l))) : Fin (4 * (k + 2 + l)) :=
  tbPack (shiftFibre k l a ⟨v.val / 4, by have := v.isLt; omega⟩) (tbLow v.val)

private theorem shiftVert_pack (k l : Nat) (a : Fin k) (f : Fin (k + l)) (x : Fin 4) :
    shiftVert k l a (tbPack f x) = tbPack (shiftFibre k l a f) x := by
  have hf := f.isLt
  have hx := x.isLt
  apply Fin.ext
  unfold shiftVert tbPack tbLow
  dsimp only
  have hdiv : (4 * f.val + x.val) / 4 = f.val := by omega
  have hmod : (4 * f.val + x.val) % 4 = x.val := by omega
  have hfeq : (⟨(4 * f.val + x.val) / 4, by omega⟩ : Fin (k + l)) = f := Fin.ext hdiv
  rw [hfeq, hmod]

private theorem shiftVert_inj (k l : Nat) (a : Fin k) : Function.Injective (shiftVert k l a) := by
  intro u v huv
  have hu := u.isLt
  have hv := v.isLt
  have h1 := tbPackBase huv
  have hfi := congrArg Fin.val (shiftFibre_inj k l a h1)
  dsimp only at hfi
  have hval := congrArg Fin.val huv
  unfold shiftVert tbPack tbLow at hval
  dsimp only at hval
  have h1v := congrArg Fin.val h1
  apply Fin.ext
  omega

private def decodeNewVert (k l : Nat) (hl : 1 ≤ l) (a : Fin k) (y : Fin 8) : Fin (4 * (k + 2 + l)) :=
  if h : y.val < 4 then
    tbPack ⟨2 + a.val, by have := a.isLt; omega⟩ ⟨y.val, h⟩
  else
    tbPack ⟨3 + a.val, by have := a.isLt; omega⟩ ⟨y.val - 4, by have := y.isLt; omega⟩

private theorem decodeNewVert_val (k l : Nat) (hl : 1 ≤ l) (a : Fin k) (y : Fin 8) :
    (decodeNewVert k l hl a y).val =
      if y.val < 4 then 4 * (2 + a.val) + y.val else 4 * (3 + a.val) + (y.val - 4) := by
  unfold decodeNewVert
  by_cases h : y.val < 4 <;> simp only [h, ↓reduceDIte, ↓reduceIte, tbPack]

private theorem decodeNewVert_inj (k l : Nat) (hl : 1 ≤ l) (a : Fin k) :
    Function.Injective (decodeNewVert k l hl a) := by
  intro y z hyz
  have hy := y.isLt
  have hz := z.isLt
  have hv := congrArg Fin.val hyz
  rw [decodeNewVert_val, decodeNewVert_val] at hv
  apply Fin.ext
  split at hv <;> split at hv <;> omega

private theorem shiftVert_ne_decodeNewVert (k l : Nat) (hl : 1 ≤ l) (a : Fin k)
    (v : Fin (4 * (k + l))) (y : Fin 8) :
    shiftVert k l a v ≠ decodeNewVert k l hl a y := by
  intro h
  have hv := congrArg Fin.val h
  have hne := shiftFibre_ne_new k l a ⟨v.val / 4, by have := v.isLt; omega⟩
  rw [decodeNewVert_val] at hv
  unfold shiftVert tbPack tbLow at hv
  dsimp only at hv
  have hy := y.isLt
  split at hv <;> omega

private theorem vert_partition (k l : Nat) (hl : 1 ≤ l) (a : Fin k) (v : Fin (4 * (k + 2 + l))) :
    (∃ u : Fin (4 * (k + l)), shiftVert k l a u = v) ∨
    (∃ y : Fin 8, decodeNewVert k l hl a y = v) := by
  have hv := v.isLt
  have ha := a.isLt
  by_cases h1 : v.val / 4 = 2 + a.val
  · right
    refine ⟨⟨v.val % 4, by omega⟩, Fin.ext ?_⟩
    rw [decodeNewVert_val]; dsimp only
    simp only [show v.val % 4 < 4 by omega, ↓reduceIte]; omega
  · by_cases h2 : v.val / 4 = 3 + a.val
    · right
      refine ⟨⟨4 + v.val % 4, by omega⟩, Fin.ext ?_⟩
      rw [decodeNewVert_val]; dsimp only
      simp only [show ¬ (4 + v.val % 4 < 4) by omega, ↓reduceIte]; omega
    · left
      by_cases hlt : v.val / 4 < 2 + a.val
      · refine ⟨⟨v.val, by omega⟩, Fin.ext ?_⟩
        unfold shiftVert tbPack tbLow; dsimp only
        rw [shiftFibre_val]; dsimp only
        simp only [hlt, ↓reduceIte]; omega
      · refine ⟨⟨v.val - 8, by omega⟩, Fin.ext ?_⟩
        unfold shiftVert tbPack tbLow; dsimp only
        rw [shiftFibre_val]; dsimp only
        have hnot : ¬ ((v.val - 8) / 4 < 2 + a.val) := by omega
        simp only [hnot, ↓reduceIte]; omega

private def shiftEdge (k l : Nat) (a : Fin k)
    (e : Fin (2 * (4 * (k + l)))) : Fin (2 * (4 * (k + 2 + l))) :=
  if h0 : e.val < 8 then ⟨e.val, by have := e.isLt; omega⟩
  else if h1 : e.val < 4 * (k + l) then
    ⟨4 * (shiftFibre k l a ⟨e.val / 4, by omega⟩).val + e.val % 4, by
      have hs := (shiftFibre k l a ⟨e.val / 4, by omega⟩).isLt
      omega⟩
  else if h2 : e.val < 4 * (k + l) + 4 * a.val then
    ⟨4 * (k + 2 + l) + (e.val - 4 * (k + l)), by have := e.isLt; omega⟩
  else
    ⟨4 * (k + 2 + l) + 8 + (e.val - 4 * (k + l)), by have := e.isLt; omega⟩

private theorem shiftEdge_val (k l : Nat) (a : Fin k)
    (e : Fin (2 * (4 * (k + l)))) :
    (shiftEdge k l a e).val =
      if e.val < 8 then e.val
      else if h1 : e.val < 4 * (k + l) then
        4 * (shiftFibre k l a ⟨e.val / 4, by omega⟩).val + e.val % 4
      else if e.val < 4 * (k + l) + 4 * a.val then
        4 * (k + 2 + l) + (e.val - 4 * (k + l))
      else
        4 * (k + 2 + l) + 8 + (e.val - 4 * (k + l)) := by
  unfold shiftEdge
  by_cases h0 : e.val < 8
  · simp only [h0, ↓reduceDIte, ↓reduceIte]
  · by_cases h1 : e.val < 4 * (k + l)
    · simp only [h0, h1, ↓reduceDIte, ↓reduceIte]
    · by_cases h2 : e.val < 4 * (k + l) + 4 * a.val
      · simp only [h0, h1, h2, ↓reduceDIte, ↓reduceIte]
      · simp only [h0, h1, h2, ↓reduceDIte, ↓reduceIte]

private def entryEdge (k l : Nat) (a : Fin k) (x : Fin 4) : Fin (2 * (4 * (k + 2 + l))) :=
  ⟨4 * (k + 2 + l) + 4 * a.val + x.val, by have := a.isLt; have := x.isLt; omega⟩

private def exitEdge (k l : Nat) (a : Fin k) (x : Fin 4) : Fin (2 * (4 * (k + 2 + l))) :=
  ⟨4 * (k + 2 + l) + 4 * (a.val + 2) + x.val, by have := a.isLt; have := x.isLt; omega⟩

private def gadgetEdge (k l : Nat) (a : Fin k) (g : Fin 12) : Fin (2 * (4 * (k + 2 + l))) :=
  if h4 : g.val < 4 then
    ⟨4 * (2 + a.val) + g.val, by have := a.isLt; omega⟩
  else if h8 : g.val < 8 then
    ⟨4 * (3 + a.val) + (g.val - 4), by have := a.isLt; omega⟩
  else
    ⟨4 * (k + 2 + l) + 4 * (a.val + 1) + (g.val - 8), by have := a.isLt; have := g.isLt; omega⟩

private theorem gadgetEdge_val (k l : Nat) (a : Fin k) (g : Fin 12) :
    (gadgetEdge k l a g).val =
      if g.val < 4 then 4 * (2 + a.val) + g.val
      else if g.val < 8 then 4 * (3 + a.val) + (g.val - 4)
      else 4 * (k + 2 + l) + 4 * (a.val + 1) + (g.val - 8) := by
  unfold gadgetEdge
  by_cases h4 : g.val < 4
  · simp only [h4, ↓reduceDIte, ↓reduceIte]
  · by_cases h8 : g.val < 8
    · simp only [h4, h8, ↓reduceDIte, ↓reduceIte]
    · simp only [h4, h8, ↓reduceDIte, ↓reduceIte]

private def isCutA (k l : Nat) (a : Fin k) (e : Fin (2 * (4 * (k + l)))) : Bool :=
  decide (4 * (k + l) + 4 * a.val ≤ e.val) && decide (e.val < 4 * (k + l) + 4 * a.val + 4)

private theorem isCutA_iff (k l : Nat) (a : Fin k) (e : Fin (2 * (4 * (k + l)))) :
    isCutA k l a e = true ↔ ∃ x : Fin 4, e = arcOneId (l := l) a x := by
  unfold isCutA arcOneId
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨e.val - (4 * (k + l) + 4 * a.val), by omega⟩, Fin.ext ?_⟩
    dsimp only; omega
  · rintro ⟨x, rfl⟩
    have hx := x.isLt
    dsimp only; omega

private theorem isCutA_false_iff (k l : Nat) (a : Fin k) (e : Fin (2 * (4 * (k + l)))) :
    isCutA k l a e = false ↔
      ¬ (4 * (k + l) + 4 * a.val ≤ e.val ∧ e.val < 4 * (k + l) + 4 * a.val + 4) := by
  unfold isCutA
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

private theorem shiftEdge_inj_noncut (k l : Nat) (_hl : 1 ≤ l) (a : Fin k)
    {e₁ e₂ : Fin (2 * (4 * (k + l)))}
    (h1 : isCutA k l a e₁ = false) (h2 : isCutA k l a e₂ = false)
    (heq : shiftEdge k l a e₁ = shiftEdge k l a e₂) : e₁ = e₂ := by
  have hc1 := (isCutA_false_iff k l a e₁).mp h1
  have hc2 := (isCutA_false_iff k l a e₂).mp h2
  have ha := a.isLt
  have he1 := e₁.isLt
  have he2 := e₂.isLt
  have h := congrArg Fin.val heq
  rw [shiftEdge_val, shiftEdge_val] at h
  by_cases a1 : e₁.val < 8 <;> by_cases a2 : e₂.val < 8
  · simp only [a1, a2, ↓reduceIte] at h; exact Fin.ext h
  · simp only [a1, a2, ↓reduceIte] at h
    split at h
    · have := shiftFibre_ge_two k l a ⟨e₂.val / 4, by omega⟩ (by dsimp only; omega); omega
    · split at h <;> omega
  · simp only [a1, a2, ↓reduceIte] at h
    split at h
    · have := shiftFibre_ge_two k l a ⟨e₁.val / 4, by omega⟩ (by dsimp only; omega); omega
    · split at h <;> omega
  · simp only [a1, a2, ↓reduceIte] at h
    by_cases b1 : e₁.val < 4 * (k + l) <;> by_cases b2 : e₂.val < 4 * (k + l)
    · simp only [b1, b2, ↓reduceDIte] at h
      have hdiv : (shiftFibre k l a ⟨e₁.val / 4, by omega⟩).val =
          (shiftFibre k l a ⟨e₂.val / 4, by omega⟩).val := by omega
      have hfi := congrArg Fin.val (shiftFibre_inj k l a (Fin.ext hdiv))
      dsimp only at hfi
      exact Fin.ext (by omega)
    · simp only [b1, b2, ↓reduceDIte] at h
      have hs := (shiftFibre k l a ⟨e₁.val / 4, by omega⟩).isLt
      split at h <;> omega
    · simp only [b1, b2, ↓reduceDIte] at h
      have hs := (shiftFibre k l a ⟨e₂.val / 4, by omega⟩).isLt
      split at h <;> omega
    · simp only [b1, b2, ↓reduceDIte] at h
      split at h <;> split at h <;> exact Fin.ext (by omega)

private theorem edge_partition_disjoint (k l : Nat) (hl : 1 ≤ l) (a : Fin k) :
    (∀ e, isCutA k l a e = false → ∀ x, shiftEdge k l a e ≠ entryEdge k l a x) ∧
    (∀ e, isCutA k l a e = false → ∀ x, shiftEdge k l a e ≠ exitEdge k l a x) ∧
    (∀ e, isCutA k l a e = false → ∀ g, shiftEdge k l a e ≠ gadgetEdge k l a g) ∧
    (∀ x y, entryEdge k l a x ≠ exitEdge k l a y) ∧
    (∀ x g, entryEdge k l a x ≠ gadgetEdge k l a g) ∧
    (∀ x g, exitEdge k l a x ≠ gadgetEdge k l a g) ∧
    Function.Injective (entryEdge k l a) ∧
    Function.Injective (exitEdge k l a) ∧
    Function.Injective (gadgetEdge k l a) := by
  have ha := a.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he x h
    have hc := (isCutA_false_iff k l a e).mp he
    have hx := x.isLt
    have hv := congrArg Fin.val h
    rw [shiftEdge_val] at hv
    unfold entryEdge at hv; dsimp only at hv
    split at hv
    · omega
    · split at hv
      · have := (shiftFibre k l a ⟨e.val / 4, by omega⟩).isLt; omega
      · split at hv <;> omega
  · intro e he x h
    have hc := (isCutA_false_iff k l a e).mp he
    have hx := x.isLt
    have hv := congrArg Fin.val h
    rw [shiftEdge_val] at hv
    unfold exitEdge at hv; dsimp only at hv
    split at hv
    · omega
    · split at hv
      · have := (shiftFibre k l a ⟨e.val / 4, by omega⟩).isLt; omega
      · split at hv <;> omega
  · intro e he g h
    have hc := (isCutA_false_iff k l a e).mp he
    have hg := g.isLt
    have hv := congrArg Fin.val h
    rw [shiftEdge_val, gadgetEdge_val] at hv
    by_cases h8 : e.val < 8
    · simp only [h8, ↓reduceIte] at hv
      split at hv <;> (try split at hv) <;> omega
    · simp only [h8, ↓reduceIte] at hv
      by_cases hloc : e.val < 4 * (k + l)
      · simp only [hloc, ↓reduceDIte] at hv
        have hne := shiftFibre_ne_new k l a ⟨e.val / 4, by omega⟩
        have hslt := (shiftFibre k l a ⟨e.val / 4, by omega⟩).isLt
        split at hv <;> (try split at hv) <;> omega
      · simp only [hloc, ↓reduceDIte] at hv
        split at hv <;> split at hv <;> (try split at hv) <;> omega
  · intro x y h; have := x.isLt; have := y.isLt
    have hv := congrArg Fin.val h; unfold entryEdge exitEdge at hv; dsimp only at hv; omega
  · intro x g h; have := x.isLt; have := g.isLt
    have hv := congrArg Fin.val h; rw [gadgetEdge_val] at hv; unfold entryEdge at hv; dsimp only at hv
    split at hv <;> (try split at hv) <;> omega
  · intro x g h; have := x.isLt; have := g.isLt
    have hv := congrArg Fin.val h; rw [gadgetEdge_val] at hv; unfold exitEdge at hv; dsimp only at hv
    split at hv <;> (try split at hv) <;> omega
  · intro x y h; have hv := congrArg Fin.val h; unfold entryEdge at hv; dsimp only at hv; exact Fin.ext (by omega)
  · intro x y h; have hv := congrArg Fin.val h; unfold exitEdge at hv; dsimp only at hv; exact Fin.ext (by omega)
  · intro g₁ g₂ h; have := g₁.isLt; have := g₂.isLt
    have hv := congrArg Fin.val h; rw [gadgetEdge_val, gadgetEdge_val] at hv
    apply Fin.ext
    split at hv <;> (try split at hv) <;> (try split at hv) <;> (try split at hv) <;> omega

private theorem edge_partition_cover (k l : Nat) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (a : Fin k)
    (e' : Fin (2 * (4 * (k + 2 + l)))) :
    (∃ e : Fin (2 * (4 * (k + l))), isCutA k l a e = false ∧ shiftEdge k l a e = e') ∨
    (∃ x : Fin 4, entryEdge k l a x = e') ∨
    (∃ x : Fin 4, exitEdge k l a x = e') ∨
    (∃ g : Fin 12, gadgetEdge k l a g = e') := by
  have he := e'.isLt
  have ha := a.isLt
  by_cases h8 : e'.val < 8
  · left
    refine ⟨⟨e'.val, by omega⟩, (isCutA_false_iff k l a _).mpr (by dsimp only; omega), Fin.ext ?_⟩
    rw [shiftEdge_val]; dsimp only; simp only [h8, ↓reduceIte]
  · by_cases hloc : e'.val < 4 * (k + 2 + l)
    · by_cases hfA : e'.val / 4 = 2 + a.val
      · right; right; right
        refine ⟨⟨e'.val % 4, by omega⟩, Fin.ext ?_⟩
        rw [gadgetEdge_val]; dsimp only
        simp only [show e'.val % 4 < 4 by omega, ↓reduceIte]; omega
      · by_cases hfB : e'.val / 4 = 3 + a.val
        · right; right; right
          refine ⟨⟨4 + e'.val % 4, by omega⟩, Fin.ext ?_⟩
          rw [gadgetEdge_val]; dsimp only
          simp only [show ¬ (4 + e'.val % 4 < 4) by omega, show 4 + e'.val % 4 < 8 by omega, ↓reduceIte]; omega
        · left
          by_cases hlt : e'.val / 4 < 2 + a.val
          · refine ⟨⟨e'.val, by omega⟩, (isCutA_false_iff k l a _).mpr (by dsimp only; omega), Fin.ext ?_⟩
            rw [shiftEdge_val]; dsimp only
            simp only [h8, show e'.val < 4 * (k + l) by omega, ↓reduceIte, ↓reduceDIte]
            rw [shiftFibre_val]; dsimp only; simp only [hlt, ↓reduceIte]; omega
          · refine ⟨⟨e'.val - 8, by omega⟩, (isCutA_false_iff k l a _).mpr (by dsimp only; omega), Fin.ext ?_⟩
            rw [shiftEdge_val]; dsimp only
            simp only [show ¬ (e'.val - 8 < 8) by omega, show e'.val - 8 < 4 * (k + l) by omega, ↓reduceIte, ↓reduceDIte]
            rw [shiftFibre_val]; dsimp only
            simp only [show ¬ ((e'.val - 8) / 4 < 2 + a.val) by omega, ↓reduceIte]; omega
    · by_cases hpre : e'.val < 4 * (k + 2 + l) + 4 * a.val
      · left
        refine ⟨⟨e'.val - 8, by omega⟩, (isCutA_false_iff k l a _).mpr (by dsimp only; omega), Fin.ext ?_⟩
        rw [shiftEdge_val]; dsimp only
        simp only [show ¬ (e'.val - 8 < 8) by omega, show ¬ (e'.val - 8 < 4 * (k + l)) by omega,
                   show e'.val - 8 < 4 * (k + l) + 4 * a.val by omega, ↓reduceIte, ↓reduceDIte]; omega
      · by_cases hent : e'.val < 4 * (k + 2 + l) + 4 * a.val + 4
        · right; left
          refine ⟨⟨e'.val - (4 * (k + 2 + l) + 4 * a.val), by omega⟩, Fin.ext ?_⟩
          unfold entryEdge; dsimp only; omega
        · by_cases hmid : e'.val < 4 * (k + 2 + l) + 4 * (a.val + 1) + 4
          · right; right; right
            refine ⟨⟨8 + (e'.val - (4 * (k + 2 + l) + 4 * (a.val + 1))), by omega⟩, Fin.ext ?_⟩
            rw [gadgetEdge_val]; dsimp only
            simp only [show ¬ (8 + (e'.val - (4 * (k + 2 + l) + 4 * (a.val + 1))) < 4) by omega,
                       show ¬ (8 + (e'.val - (4 * (k + 2 + l) + 4 * (a.val + 1))) < 8) by omega, ↓reduceIte]; omega
          · by_cases hext : e'.val < 4 * (k + 2 + l) + 4 * (a.val + 2) + 4
            · right; right; left
              refine ⟨⟨e'.val - (4 * (k + 2 + l) + 4 * (a.val + 2)), by omega⟩, Fin.ext ?_⟩
              unfold exitEdge; dsimp only; omega
            · left
              refine ⟨⟨e'.val - 16, by omega⟩, (isCutA_false_iff k l a _).mpr (by dsimp only; omega), Fin.ext ?_⟩
              rw [shiftEdge_val]; dsimp only
              simp only [show ¬ (e'.val - 16 < 8) by omega, show ¬ (e'.val - 16 < 4 * (k + l)) by omega,
                         show ¬ (e'.val - 16 < 4 * (k + l) + 4 * a.val) by omega, ↓reduceIte, ↓reduceDIte]; omega

private theorem shiftEdge_ends {k l p q : Nat}
    (hk : 3 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (a : Fin k) (e : Fin (2 * (4 * (k + l)))) (hnc : isCutA k l a e = false) :
    (FGraphAlg (k + 2) l p q (by omega) hl (by omega) hp hq).ends (shiftEdge k l a e) =
    (shiftVert k l a ((FGraphAlg k l p q (by omega) hl hkl hp hq).ends e).1,
     shiftVert k l a ((FGraphAlg k l p q (by omega) hl hkl hp hq).ends e).2) := by
  have hc := (isCutA_false_iff k l a e).mp hnc
  have he := e.isLt
  have ha := a.isLt
  show (tbAlgEnds (k + 2) l ⟨p, hp⟩ ⟨q, hq⟩ (by omega) hl (by omega) (shiftEdge k l a e)).val =
       (shiftVert k l a (tbAlgEnds k l ⟨p, hp⟩ ⟨q, hq⟩ (by omega) hl hkl e).val.1,
        shiftVert k l a (tbAlgEnds k l ⟨p, hp⟩ ⟨q, hq⟩ (by omega) hl hkl e).val.2)
  by_cases h4 : e.val < 4
  · have hv : (shiftEdge k l a e).val = e.val := by rw [shiftEdge_val]; simp only [show e.val < 8 by omega, ↓reduceIte]
    unfold tbAlgEnds; dsimp only
    simp only [h4, hv, ↓reduceIte, tbCross, shiftVert_pack]
    apply Prod.ext <;> (apply Fin.ext; simp only [tbPack, shiftFibre_val, show 0 < 2 + a.val by omega, show 1 < 2 + a.val by omega, ↓reduceIte])
  · by_cases h6 : e.val < 6
    · have hv : (shiftEdge k l a e).val = e.val := by rw [shiftEdge_val]; simp only [show e.val < 8 by omega, ↓reduceIte]
      unfold tbAlgEnds; dsimp only
      simp only [h4, h6, hv, ↓reduceIte, tbLocal, shiftVert_pack]
      apply Prod.ext <;> (apply Fin.ext; simp only [tbPack, shiftFibre_val, show 0 < 2 + a.val by omega, ↓reduceIte])
    · by_cases h8 : e.val < 8
      · have hv : (shiftEdge k l a e).val = e.val := by rw [shiftEdge_val]; simp only [h8, ↓reduceIte]
        unfold tbAlgEnds; dsimp only
        simp only [h4, h6, h8, hv, ↓reduceIte, tbLocal, shiftVert_pack]
        apply Prod.ext <;> (apply Fin.ext; simp only [tbPack, shiftFibre_val, show 1 < 2 + a.val by omega, ↓reduceIte])
      · by_cases hloc : e.val < 4 * (k + l)
        · have hsf2 := shiftFibre_ge_two k l a ⟨e.val / 4, by omega⟩ (by dsimp only; omega)
          have hsflt := (shiftFibre k l a ⟨e.val / 4, by omega⟩).isLt
          have hv : (shiftEdge k l a e).val =
              4 * (shiftFibre k l a ⟨e.val / 4, by omega⟩).val + e.val % 4 := by
            rw [shiftEdge_val]; simp only [h8, hloc, ↓reduceIte, ↓reduceDIte]
          unfold tbAlgEnds; dsimp only
          simp only [h4, h6, h8, hloc,
                     show ¬ (shiftEdge k l a e).val < 4 by omega,
                     show ¬ (shiftEdge k l a e).val < 6 by omega,
                     show ¬ (shiftEdge k l a e).val < 8 by omega,
                     show (shiftEdge k l a e).val < 4 * (k + 2 + l) by omega,
                     ↓reduceIte, ↓reduceDIte, tbLocal, shiftVert_pack]
          have hlow : tbLow (shiftEdge k l a e).val = tbLow e.val := by
            apply Fin.ext; change (shiftEdge k l a e).val % 4 = e.val % 4; omega
          have hdiv : (⟨(shiftEdge k l a e).val / 4, by omega⟩ : Fin (k + 2 + l)) =
              shiftFibre k l a ⟨e.val / 4, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hlow, hdiv]
        · by_cases hpre : e.val < 4 * (k + l) + 4 * a.val
          · have hv : (shiftEdge k l a e).val = 4 * (k + 2 + l) + (e.val - 4 * (k + l)) := by
              rw [shiftEdge_val]; simp only [h8, hloc, hpre, ↓reduceIte, ↓reduceDIte]
            have harc1 : e.val < 4 * (k + l) + 4 * k := by omega
            unfold tbAlgEnds; dsimp only
            simp only [h4, h6, h8, hloc, harc1,
                       show ¬ (shiftEdge k l a e).val < 4 by omega,
                       show ¬ (shiftEdge k l a e).val < 6 by omega,
                       show ¬ (shiftEdge k l a e).val < 8 by omega,
                       show ¬ (shiftEdge k l a e).val < 4 * (k + 2 + l) by omega,
                       show (shiftEdge k l a e).val < 4 * (k + 2 + l) + 4 * (k + 2) by omega,
                       ↓reduceIte, ↓reduceDIte, tbArc, tbCross, shiftVert_pack]
            have hlow : tbLow (shiftEdge k l a e).val = tbLow e.val := by
              apply Fin.ext; change (shiftEdge k l a e).val % 4 = e.val % 4; omega
            have hstep : ((shiftEdge k l a e).val - 4 * (k + 2 + l)) / 4 =
                (e.val - 4 * (k + l)) / 4 := by omega
            have hslt : (e.val - 4 * (k + l)) / 4 < a.val := by omega
            apply Prod.ext
            · apply Fin.ext; simp only [tbPack, shiftFibre_val, hlow, hstep]
              split <;> (try split) <;> omega
            · apply Fin.ext; simp only [tbPack, shiftFibre_val, hlow, hstep,
                show ¬ (e.val - 4 * (k + l)) / 4 + 1 = k by omega,
                show ¬ (e.val - 4 * (k + l)) / 4 + 1 = k + 2 by omega, ↓reduceIte]
              split <;> omega
          · by_cases harc1 : e.val < 4 * (k + l) + 4 * k
            · have hv : (shiftEdge k l a e).val = 4 * (k + 2 + l) + 8 + (e.val - 4 * (k + l)) := by
                rw [shiftEdge_val]; simp only [h8, hloc, hpre, ↓reduceIte, ↓reduceDIte]
              unfold tbAlgEnds; dsimp only
              simp only [h4, h6, h8, hloc, harc1,
                         show ¬ (shiftEdge k l a e).val < 4 by omega,
                         show ¬ (shiftEdge k l a e).val < 6 by omega,
                         show ¬ (shiftEdge k l a e).val < 8 by omega,
                         show ¬ (shiftEdge k l a e).val < 4 * (k + 2 + l) by omega,
                         show (shiftEdge k l a e).val < 4 * (k + 2 + l) + 4 * (k + 2) by omega,
                         ↓reduceIte, ↓reduceDIte, tbArc, tbCross, shiftVert_pack]
              have hlow : tbLow (shiftEdge k l a e).val = tbLow e.val := by
                apply Fin.ext; change (shiftEdge k l a e).val % 4 = e.val % 4; omega
              have hs_gt : a.val < (e.val - 4 * (k + l)) / 4 := by omega
              have hstep : ((shiftEdge k l a e).val - 4 * (k + 2 + l)) / 4 =
                  (e.val - 4 * (k + l)) / 4 + 2 := by omega
              apply Prod.ext
              · apply Fin.ext; simp only [tbPack, shiftFibre_val, hlow, hstep,
                  show ¬ (e.val - 4 * (k + l)) / 4 = 0 by omega,
                  show ¬ (e.val - 4 * (k + l)) / 4 + 2 = 0 by omega, ↓reduceIte]
                split <;> omega
              · apply Fin.ext; simp only [tbPack, shiftFibre_val, hlow, hstep]
                by_cases hlast : (e.val - 4 * (k + l)) / 4 + 1 = k
                · simp only [hlast, show (e.val - 4 * (k + l)) / 4 + 2 + 1 = k + 2 by omega,
                             show 1 < 2 + a.val by omega, ↓reduceIte]
                · simp only [hlast, show ¬ (e.val - 4 * (k + l)) / 4 + 2 + 1 = k + 2 by omega, ↓reduceIte]
                  split <;> omega
            · have hv : (shiftEdge k l a e).val = 4 * (k + 2 + l) + 8 + (e.val - 4 * (k + l)) := by
                rw [shiftEdge_val]; simp only [h8, hloc, hpre, ↓reduceIte, ↓reduceDIte]
              unfold tbAlgEnds; dsimp only
              simp only [h4, h6, h8, hloc, harc1,
                         show ¬ (shiftEdge k l a e).val < 4 by omega,
                         show ¬ (shiftEdge k l a e).val < 6 by omega,
                         show ¬ (shiftEdge k l a e).val < 8 by omega,
                         show ¬ (shiftEdge k l a e).val < 4 * (k + 2 + l) by omega,
                         show ¬ (shiftEdge k l a e).val < 4 * (k + 2 + l) + 4 * (k + 2) by omega,
                         ↓reduceIte, ↓reduceDIte, tbArc, tbCross, shiftVert_pack]
              have hlow : tbLow (shiftEdge k l a e).val = tbLow e.val := by
                apply Fin.ext; change (shiftEdge k l a e).val % 4 = e.val % 4; omega
              have hstep : ((shiftEdge k l a e).val - (4 * (k + 2 + l) + 4 * (k + 2))) / 4 =
                  (e.val - (4 * (k + l) + 4 * k)) / 4 := by omega
              apply Prod.ext
              · apply Fin.ext; simp only [tbPack, shiftFibre_val, hlow, hstep]
                split <;> (try split) <;> omega
              · apply Fin.ext; simp only [tbPack, shiftFibre_val, hlow, hstep]
                split <;> (try split) <;> omega

private theorem cutA_ends {k l p q : Nat}
    (hk : 3 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (a : Fin k) (x : Fin 4) :
    let e0 := (FGraphAlg k l p q (by omega) hl hkl hp hq).ends (arcOneId (l := l) a x)
    let eEnt := (FGraphAlg (k + 2) l p q (by omega) hl (by omega) hp hq).ends (entryEdge k l a x)
    let eExt := (FGraphAlg (k + 2) l p q (by omega) hl (by omega) hp hq).ends (exitEdge k l a x)
    eEnt = (shiftVert k l a e0.1, decodeNewVert k l hl a ⟨x.val, by have := x.isLt; omega⟩) ∧
    eExt = (decodeNewVert k l hl a ⟨4 + x.val, by have := x.isLt; omega⟩, shiftVert k l a e0.2) := by
  have ha := a.isLt
  have hx := x.isLt
  dsimp only
  constructor
  · show (tbAlgEnds (k + 2) l ⟨p, hp⟩ ⟨q, hq⟩ (by omega) hl (by omega) (entryEdge k l a x)).val =
         (shiftVert k l a (tbAlgEnds k l ⟨p, hp⟩ ⟨q, hq⟩ (by omega) hl hkl (arcOneId (l := l) a x)).val.1,
          decodeNewVert k l hl a ⟨x.val, by omega⟩)
    unfold tbAlgEnds entryEdge arcOneId; dsimp only
    simp only [show ¬ (4 * (k + 2 + l) + 4 * a.val + x.val < 4) by omega,
               show ¬ (4 * (k + 2 + l) + 4 * a.val + x.val < 6) by omega,
               show ¬ (4 * (k + 2 + l) + 4 * a.val + x.val < 8) by omega,
               show ¬ (4 * (k + 2 + l) + 4 * a.val + x.val < 4 * (k + 2 + l)) by omega,
               show 4 * (k + 2 + l) + 4 * a.val + x.val < 4 * (k + 2 + l) + 4 * (k + 2) by omega,
               show ¬ (4 * (k + l) + 4 * a.val + x.val < 4) by omega,
               show ¬ (4 * (k + l) + 4 * a.val + x.val < 6) by omega,
               show ¬ (4 * (k + l) + 4 * a.val + x.val < 8) by omega,
               show ¬ (4 * (k + l) + 4 * a.val + x.val < 4 * (k + l)) by omega,
               show 4 * (k + l) + 4 * a.val + x.val < 4 * (k + l) + 4 * k by omega,
               ↓reduceIte, ↓reduceDIte, tbArc, tbCross, shiftVert_pack]
    have hlow1 : tbLow (4 * (k + 2 + l) + 4 * a.val + x.val) = x :=
      Fin.ext (by change (4 * (k + 2 + l) + 4 * a.val + x.val) % 4 = x.val; omega)
    have hlow2 : tbLow (4 * (k + l) + 4 * a.val + x.val) = x :=
      Fin.ext (by change (4 * (k + l) + 4 * a.val + x.val) % 4 = x.val; omega)
    have hs1 : (4 * (k + 2 + l) + 4 * a.val + x.val - 4 * (k + 2 + l)) / 4 = a.val := by omega
    have hs2 : (4 * (k + l) + 4 * a.val + x.val - 4 * (k + l)) / 4 = a.val := by omega
    apply Prod.ext
    · apply Fin.ext; simp only [tbPack, shiftFibre_val, hlow1, hlow2, hs1, hs2]
      split <;> (try split) <;> omega
    · apply Fin.ext; rw [decodeNewVert_val]; dsimp only
      simp only [tbPack, hlow1, hs1, hx, show ¬ a.val + 1 = k + 2 by omega, ↓reduceIte]
  · show (tbAlgEnds (k + 2) l ⟨p, hp⟩ ⟨q, hq⟩ (by omega) hl (by omega) (exitEdge k l a x)).val =
         (decodeNewVert k l hl a ⟨4 + x.val, by omega⟩,
          shiftVert k l a (tbAlgEnds k l ⟨p, hp⟩ ⟨q, hq⟩ (by omega) hl hkl (arcOneId (l := l) a x)).val.2)
    unfold tbAlgEnds exitEdge arcOneId; dsimp only
    simp only [show ¬ (4 * (k + 2 + l) + 4 * (a.val + 2) + x.val < 4) by omega,
               show ¬ (4 * (k + 2 + l) + 4 * (a.val + 2) + x.val < 6) by omega,
               show ¬ (4 * (k + 2 + l) + 4 * (a.val + 2) + x.val < 8) by omega,
               show ¬ (4 * (k + 2 + l) + 4 * (a.val + 2) + x.val < 4 * (k + 2 + l)) by omega,
               show 4 * (k + 2 + l) + 4 * (a.val + 2) + x.val < 4 * (k + 2 + l) + 4 * (k + 2) by omega,
               show ¬ (4 * (k + l) + 4 * a.val + x.val < 4) by omega,
               show ¬ (4 * (k + l) + 4 * a.val + x.val < 6) by omega,
               show ¬ (4 * (k + l) + 4 * a.val + x.val < 8) by omega,
               show ¬ (4 * (k + l) + 4 * a.val + x.val < 4 * (k + l)) by omega,
               show 4 * (k + l) + 4 * a.val + x.val < 4 * (k + l) + 4 * k by omega,
               ↓reduceIte, ↓reduceDIte, tbArc, tbCross, shiftVert_pack]
    have hlow1 : tbLow (4 * (k + 2 + l) + 4 * (a.val + 2) + x.val) = x :=
      Fin.ext (by change (4 * (k + 2 + l) + 4 * (a.val + 2) + x.val) % 4 = x.val; omega)
    have hlow2 : tbLow (4 * (k + l) + 4 * a.val + x.val) = x :=
      Fin.ext (by change (4 * (k + l) + 4 * a.val + x.val) % 4 = x.val; omega)
    have hs1 : (4 * (k + 2 + l) + 4 * (a.val + 2) + x.val - 4 * (k + 2 + l)) / 4 = a.val + 2 := by omega
    have hs2 : (4 * (k + l) + 4 * a.val + x.val - 4 * (k + l)) / 4 = a.val := by omega
    apply Prod.ext
    · apply Fin.ext; rw [decodeNewVert_val]; dsimp only
      simp only [tbPack, hlow1, hs1, show ¬ (4 + x.val < 4) by omega, show ¬ a.val + 2 = 0 by omega, ↓reduceIte]
      omega
    · apply Fin.ext; simp only [tbPack, shiftFibre_val, hlow1, hlow2, hs1, hs2]
      by_cases hlast : a.val + 1 = k
      · simp only [hlast, show a.val + 2 + 1 = k + 2 by omega, show 1 < 2 + a.val by omega, ↓reduceIte]
      · simp only [hlast, show ¬ a.val + 2 + 1 = k + 2 by omega, show ¬ (2 + a.val < 2 + a.val) by omega, ↓reduceIte]
        omega

private theorem tbReq_lt8 : ∀ t : Fin 12, (tbRequiredEdge t).1 < 8 ∧ (tbRequiredEdge t).2 < 8 := by
  decide

private theorem gadgetEdge_ends {k l p q : Nat}
    (hk : 3 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (a : Fin k) (g : Fin 12) :
    let pr := tbRequiredEdge g
    (FGraphAlg (k + 2) l p q (by omega) hl (by omega) hp hq).ends (gadgetEdge k l a g) =
    (decodeNewVert k l hl a ⟨pr.1, (tbReq_lt8 g).1⟩,
     decodeNewVert k l hl a ⟨pr.2, (tbReq_lt8 g).2⟩) := by
  have ha := a.isLt
  have hg := g.isLt
  dsimp only
  show (tbAlgEnds (k + 2) l ⟨p, hp⟩ ⟨q, hq⟩ (by omega) hl (by omega) (gadgetEdge k l a g)).val = _
  by_cases hg4 : g.val < 4
  · have hv : (gadgetEdge k l a g).val = 4 * (2 + a.val) + g.val := by
      rw [gadgetEdge_val]; simp only [hg4, ↓reduceIte]
    unfold tbAlgEnds tbRequiredEdge; dsimp only
    simp only [hg4, ↓reduceIte,
               show ¬ (gadgetEdge k l a g).val < 4 by omega,
               show ¬ (gadgetEdge k l a g).val < 6 by omega,
               show ¬ (gadgetEdge k l a g).val < 8 by omega,
               show (gadgetEdge k l a g).val < 4 * (k + 2 + l) by omega,
               ↓reduceDIte, tbLocal]
    have hlow : tbLow (gadgetEdge k l a g).val = tbLow g.val :=
      Fin.ext (by change (gadgetEdge k l a g).val % 4 = g.val % 4; omega)
    have hsq1 := (tbSquare (tbLow g.val)).1.isLt
    have hsq2 := (tbSquare (tbLow g.val)).2.isLt
    apply Prod.ext
    · apply Fin.ext; rw [decodeNewVert_val]; dsimp only
      simp only [tbPack, hlow, hsq1, ↓reduceIte]; omega
    · apply Fin.ext; rw [decodeNewVert_val]; dsimp only
      simp only [tbPack, hlow, hsq2, ↓reduceIte]; omega
  · by_cases hg8 : g.val < 8
    · have hv : (gadgetEdge k l a g).val = 4 * (3 + a.val) + (g.val - 4) := by
        rw [gadgetEdge_val]; simp only [hg4, hg8, ↓reduceIte]
      unfold tbAlgEnds tbRequiredEdge; dsimp only
      simp only [hg4, hg8, ↓reduceIte,
                 show ¬ (gadgetEdge k l a g).val < 4 by omega,
                 show ¬ (gadgetEdge k l a g).val < 6 by omega,
                 show ¬ (gadgetEdge k l a g).val < 8 by omega,
                 show (gadgetEdge k l a g).val < 4 * (k + 2 + l) by omega,
                 ↓reduceDIte, tbLocal]
      have hlow : tbLow (gadgetEdge k l a g).val = tbLow g.val :=
        Fin.ext (by change (gadgetEdge k l a g).val % 4 = g.val % 4; omega)
      apply Prod.ext
      · apply Fin.ext; rw [decodeNewVert_val]; dsimp only
        simp only [tbPack, hlow, show ¬ (4 + (tbSquare (tbLow g.val)).1.val < 4) by omega, ↓reduceIte]; omega
      · apply Fin.ext; rw [decodeNewVert_val]; dsimp only
        simp only [tbPack, hlow, show ¬ (4 + (tbSquare (tbLow g.val)).2.val < 4) by omega, ↓reduceIte]; omega
    · have hv : (gadgetEdge k l a g).val = 4 * (k + 2 + l) + 4 * (a.val + 1) + (g.val - 8) := by
        rw [gadgetEdge_val]; simp only [hg4, hg8, ↓reduceIte]
      unfold tbAlgEnds tbRequiredEdge; dsimp only
      simp only [hg4, hg8, ↓reduceIte,
                 show ¬ (gadgetEdge k l a g).val < 4 by omega,
                 show ¬ (gadgetEdge k l a g).val < 6 by omega,
                 show ¬ (gadgetEdge k l a g).val < 8 by omega,
                 show ¬ (gadgetEdge k l a g).val < 4 * (k + 2 + l) by omega,
                 show (gadgetEdge k l a g).val < 4 * (k + 2 + l) + 4 * (k + 2) by omega,
                 ↓reduceDIte, tbArc, tbCross]
      have hlow : tbLow (gadgetEdge k l a g).val = ⟨g.val - 8, by omega⟩ :=
        Fin.ext (by change (gadgetEdge k l a g).val % 4 = g.val - 8; omega)
      have hstep : ((gadgetEdge k l a g).val - 4 * (k + 2 + l)) / 4 = a.val + 1 := by omega
      apply Prod.ext
      · apply Fin.ext; rw [decodeNewVert_val]; dsimp only
        simp only [tbPack, hlow, hstep, show g.val - 8 < 4 by omega, show ¬ a.val + 1 = 0 by omega, ↓reduceIte]; omega
      · apply Fin.ext; rw [decodeNewVert_val]; dsimp only
        simp only [tbPack, hlow, hstep, show ¬ (4 + (g.val - 8) < 4) by omega, show ¬ a.val + 1 + 1 = k + 2 by omega, ↓reduceIte]; omega

/-! ### Part 2: Splicing One Step and Global `flatMap` Chain -/

private def spliceStep {k l p q : Nat}
    (hk : 3 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (a : Fin k) (mask : Fin 16)
    (u : Fin (4 * (k + l))) (e : Fin (2 * (4 * (k + l)))) :
    List (Fin (4 * (k + 2 + l)) × Fin (2 * (4 * (k + 2 + l)))) :=
  if hcut : isCutA k l a e = true then
    let x : Fin 4 := ⟨e.val - (4 * (k + l) + 4 * a.val), by
      unfold isCutA at hcut; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcut; omega⟩
    let ys := twoLayerRoute mask x.val
    let e0 := (FGraphAlg k l p q (by omega) hl hkl hp hq).ends (arcOneId (l := l) a x)
    if u = e0.1 then
      (shiftVert k l a u, entryEdge k l a x) ::
      ((routePairs ys).map (fun pr =>
        (decodeNewVert k l hl a ⟨pr.1 % 8, Nat.mod_lt _ (by decide)⟩,
         gadgetEdge k l a (normPairToFin12 pr.1 pr.2))) ++
      [(decodeNewVert k l hl a ⟨4 + x.val, by have := x.isLt; omega⟩, exitEdge k l a x)])
    else
      (shiftVert k l a u, exitEdge k l a x) ::
      ((routePairs ys.reverse).map (fun pr =>
        (decodeNewVert k l hl a ⟨pr.1 % 8, Nat.mod_lt _ (by decide)⟩,
         gadgetEdge k l a (normPairToFin12 pr.1 pr.2))) ++
      [(decodeNewVert k l hl a ⟨x.val, by have := x.isLt; omega⟩, entryEdge k l a x)])
  else
    [(shiftVert k l a u, shiftEdge k l a e)]


private theorem spliceStep_eq_fwd {k l p q : Nat}
    (hk : 3 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (a : Fin k) (mask : Fin 16) (u : Fin (4 * (k + l))) (x : Fin 4)
    (hdir : u = ((FGraphAlg k l p q (by omega) hl hkl hp hq).ends (arcOneId (l := l) a x)).1) :
    spliceStep hk hl hkl hp hq a mask u (arcOneId (l := l) a x) =
      (shiftVert k l a u, entryEdge k l a x) ::
      ((routePairs (twoLayerRoute mask x.val)).map (fun pr =>
        (decodeNewVert k l hl a ⟨pr.1 % 8, Nat.mod_lt _ (by decide)⟩,
         gadgetEdge k l a (normPairToFin12 pr.1 pr.2))) ++
      [(decodeNewVert k l hl a ⟨4 + x.val, by have := x.isLt; omega⟩, exitEdge k l a x)]) := by
  have hcut : isCutA k l a (arcOneId (l := l) a x) = true := (isCutA_iff k l a _).mpr ⟨x, rfl⟩
  have hx : (⟨(arcOneId (k := k) (l := l) a x).val - (4 * (k + l) + 4 * a.val), by
      unfold isCutA at hcut; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcut; omega⟩ : Fin 4) = x := by
    apply Fin.ext; unfold arcOneId; dsimp only; omega
  have hxval : (arcOneId (k := k) (l := l) a x).val - (4 * (k + l) + 4 * a.val) = x.val := by
    unfold arcOneId; dsimp only; omega
  unfold spliceStep
  simp only [hcut, ↓reduceDIte, hxval, hdir, ↓reduceIte]

private theorem spliceStep_eq_bwd {k l p q : Nat}
    (hk : 3 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (a : Fin k) (mask : Fin 16) (u : Fin (4 * (k + l))) (x : Fin 4)
    (hdir : u ≠ ((FGraphAlg k l p q (by omega) hl hkl hp hq).ends (arcOneId (l := l) a x)).1) :
    spliceStep hk hl hkl hp hq a mask u (arcOneId (l := l) a x) =
      (shiftVert k l a u, exitEdge k l a x) ::
      ((routePairs (twoLayerRoute mask x.val).reverse).map (fun pr =>
        (decodeNewVert k l hl a ⟨pr.1 % 8, Nat.mod_lt _ (by decide)⟩,
         gadgetEdge k l a (normPairToFin12 pr.1 pr.2))) ++
      [(decodeNewVert k l hl a ⟨x.val, by have := x.isLt; omega⟩, entryEdge k l a x)]) := by
  have hcut : isCutA k l a (arcOneId (l := l) a x) = true := (isCutA_iff k l a _).mpr ⟨x, rfl⟩
  have hx : (⟨(arcOneId (k := k) (l := l) a x).val - (4 * (k + l) + 4 * a.val), by
      unfold isCutA at hcut; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcut; omega⟩ : Fin 4) = x := by
    apply Fin.ext; unfold arcOneId; dsimp only; omega
  have hxval : (arcOneId (k := k) (l := l) a x).val - (4 * (k + l) + 4 * a.val) = x.val := by
    unfold arcOneId; dsimp only; omega
  unfold spliceStep
  simp only [hcut, ↓reduceDIte, hxval, hdir, ↓reduceIte]

private theorem spliceStep_eq_noncut {k l p q : Nat}
    (hk : 3 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (a : Fin k) (mask : Fin 16) (u : Fin (4 * (k + l))) (e : Fin (2 * (4 * (k + l))))
    (hnc : isCutA k l a e = false) :
    spliceStep hk hl hkl hp hq a mask u e = [(shiftVert k l a u, shiftEdge k l a e)] := by
  unfold spliceStep
  simp only [hnc, Bool.false_eq_true, ↓reduceDIte]

private theorem spliceStep_head {k l p q : Nat}
    (hk : 3 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (a : Fin k) (mask : Fin 16)
    (u : Fin (4 * (k + l))) (e : Fin (2 * (4 * (k + l)))) :
    (spliceStep hk hl hkl hp hq a mask u e).head?.map Prod.fst = some (shiftVert k l a u) := by
  cases hcut : isCutA k l a e
  · rw [spliceStep_eq_noncut hk hl hkl hp hq a mask u e hcut]; rfl
  · rcases (isCutA_iff k l a e).mp hcut with ⟨x, rfl⟩
    by_cases hdir : u = ((FGraphAlg k l p q (by omega) hl hkl hp hq).ends (arcOneId (l := l) a x)).1
    · rw [spliceStep_eq_fwd hk hl hkl hp hq a mask u x hdir]; rfl
    · rw [spliceStep_eq_bwd hk hl hkl hp hq a mask u x hdir]; rfl

private theorem routeBlk_chain {k l p q : Nat}
    (hk : 3 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (a : Fin k)
    (u' v' : Fin (4 * (k + 2 + l)))
    (eFirst eLast : Fin (2 * (4 * (k + 2 + l))))
    (ys : List Nat) (firstVal lastVal : Fin 8)
    (hlen2 : 2 ≤ ys.length)
    (hfirst : ys[0]'(by omega) = firstVal.val)
    (hlast : ys[ys.length - 1]'(by omega) = lastVal.val)
    (hlt8 : ∀ z ∈ ys, z < 8)
    (hpairs : ∀ pr ∈ routePairs ys, normPair pr.1 pr.2 = tbRequiredEdge (normPairToFin12 pr.1 pr.2))
    (hEndFirst : SameUndirEdge u' (decodeNewVert k l hl a firstVal)
      ((FGraphAlg (k + 2) l p q (by omega) hl (by omega) hp hq).ends eFirst).1
      ((FGraphAlg (k + 2) l p q (by omega) hl (by omega) hp hq).ends eFirst).2)
    (hEndLast : SameUndirEdge (decodeNewVert k l hl a lastVal) v'
      ((FGraphAlg (k + 2) l p q (by omega) hl (by omega) hp hq).ends eLast).1
      ((FGraphAlg (k + 2) l p q (by omega) hl (by omega) hp hq).ends eLast).2) :
    let G' := FGraphAlg (k + 2) l p q (by omega) hl (by omega) hp hq
    let mid := (routePairs ys).map (fun pr =>
      (decodeNewVert k l hl a ⟨pr.1 % 8, Nat.mod_lt _ (by decide)⟩,
       gadgetEdge k l a (normPairToFin12 pr.1 pr.2)))
    let blk := (u', eFirst) :: (mid ++ [(decodeNewVert k l hl a lastVal, eLast)])
    ∀ (idx : Nat) (hidx : idx < blk.length),
      let cur := blk[idx]
      let nxtV := if h' : idx + 1 < blk.length then blk[idx + 1].1 else v'
      SameUndirEdge cur.1 nxtV (G'.ends cur.2).1 (G'.ends cur.2).2 := by
  intro G' mid blk idx hidx
  have hplen : (routePairs ys).length = ys.length - 1 := by
    cases ys with
    | nil => simp at hlen2
    | cons _ _ => simp [routePairs]
  have hmlen : mid.length = ys.length - 1 := by simp [mid, hplen]
  have hblen : blk.length = ys.length + 1 := by simp [blk, hmlen]; omega
  have hpair_get : ∀ (j : Nat) (hj : j < ys.length - 1),
      (routePairs ys)[j]'(by omega) = (ys[j]'(by omega), ys[j + 1]'(by omega)) := by
    intro j hj
    simp [routePairs]
  cases idx with
  | zero =>
    have h1lt : 1 < blk.length := by omega
    dsimp only
    simp only [h1lt, ↓reduceDIte]
    have hcur : blk[0]'hidx = (u', eFirst) := rfl
    have hnxt : (blk[1]'h1lt).1 = decodeNewVert k l hl a firstVal := by
      change ((mid ++ [(decodeNewVert k l hl a lastVal, eLast)])[0]'(by simp [hmlen])).1 = _
      rw [List.getElem_append_left (by omega : 0 < mid.length)]
      dsimp only [mid]
      rw [List.getElem_map, hpair_get 0 (by omega), hfirst]
      exact congrArg (decodeNewVert k l hl a) (Fin.ext (by dsimp only; have := firstVal.isLt; omega))
    rw [hcur, hnxt]
    exact hEndFirst
  | succ j =>
    dsimp only
    by_cases hj : j < ys.length - 1
    · have hcur : blk[j + 1]'hidx =
          (decodeNewVert k l hl a ⟨(ys[j]'(by omega)) % 8, Nat.mod_lt _ (by decide)⟩,
           gadgetEdge k l a (normPairToFin12 (ys[j]'(by omega)) (ys[j + 1]'(by omega)))) := by
        change (mid ++ [(decodeNewVert k l hl a lastVal, eLast)])[j]'(by simp [hmlen]; omega) = _
        rw [List.getElem_append_left (by omega : j < mid.length)]
        dsimp only [mid]
        rw [List.getElem_map, hpair_get j hj]
      have hj1lt : j + 1 + 1 < blk.length := by omega
      simp only [hj1lt, ↓reduceDIte]
      have hu_lt : ys[j]'(by omega) < 8 := hlt8 _ (List.getElem_mem (by omega))
      have hv_lt : ys[j + 1]'(by omega) < 8 := hlt8 _ (List.getElem_mem (by omega))
      have hnxt : (blk[j + 1 + 1]'hj1lt).1 = decodeNewVert k l hl a ⟨ys[j + 1]'(by omega), hv_lt⟩ := by
        change ((mid ++ [(decodeNewVert k l hl a lastVal, eLast)])[j + 1]'(by simp [hmlen]; omega)).1 = _
        by_cases hj' : j + 1 < ys.length - 1
        · rw [List.getElem_append_left (by omega : j + 1 < mid.length)]
          dsimp only [mid]
          rw [List.getElem_map, hpair_get (j + 1) hj']
          exact congrArg (decodeNewVert k l hl a) (Fin.ext (by dsimp only; omega))
        · rw [List.getElem_append_right (by omega : mid.length ≤ j + 1)]
          have hsub0 : j + 1 - mid.length = 0 := by omega
          have hjeq : j + 1 = ys.length - 1 := by omega
          have hget0 : ([(decodeNewVert k l hl a lastVal, eLast)][j + 1 - mid.length]'(by simp; omega)).1 =
              decodeNewVert k l hl a lastVal := by
            simp only [hsub0, List.getElem_cons_zero]
          rw [hget0]
          exact congrArg (decodeNewVert k l hl a) (Fin.ext (by dsimp only; rw [← hlast]; congr 1; exact hjeq.symm))
      rw [hcur, hnxt]
      have hgEnds := gadgetEdge_ends hk hl hkl hp hq a (normPairToFin12 (ys[j]'(by omega)) (ys[j + 1]'(by omega)))
      dsimp only at hgEnds
      dsimp only [G']
      rw [hgEnds]
      have hmod1 : (⟨(ys[j]'(by omega)) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) =
          ⟨ys[j]'(by omega), hu_lt⟩ := Fin.ext (by dsimp only; omega)
      rw [hmod1]
      have hpr_ok : normPair (ys[j]'(by omega)) (ys[j + 1]'(by omega)) =
          tbRequiredEdge (normPairToFin12 (ys[j]'(by omega)) (ys[j + 1]'(by omega))) := by
        have hmem : (routePairs ys)[j]'(by omega) ∈ routePairs ys := List.getElem_mem (by omega)
        rw [hpair_get j hj] at hmem
        exact hpairs _ hmem
      unfold normPair at hpr_ok
      split at hpr_ok
      · left
        have h1 := congrArg Prod.fst hpr_ok.symm
        have h2 := congrArg Prod.snd hpr_ok.symm
        exact ⟨by congr 1; exact Fin.ext h1.symm, by congr 1; exact Fin.ext h2.symm⟩
      · right
        have h1 := congrArg Prod.fst hpr_ok.symm
        have h2 := congrArg Prod.snd hpr_ok.symm
        exact ⟨by congr 1; exact Fin.ext h2.symm, by congr 1; exact Fin.ext h1.symm⟩
    · have hj_eq : j = ys.length - 1 := by omega
      have hnot : ¬ (j + 1 + 1 < blk.length) := by omega
      simp only [hnot, ↓reduceDIte]
      have hcur : blk[j + 1]'hidx = (decodeNewVert k l hl a lastVal, eLast) := by
        change (mid ++ [(decodeNewVert k l hl a lastVal, eLast)])[j]'(by simp [hmlen]; omega) = _
        rw [List.getElem_append_right (by omega : mid.length ≤ j)]
        have hsub0 : j - mid.length = 0 := by omega
        simp only [hsub0, List.getElem_cons_zero]
      rw [hcur]
      exact hEndLast

private theorem spliceStep_chain {k l p q : Nat}
    (hk : 3 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (a : Fin k) (mask : Fin 16) (hm1 : 0 < mask.val) (hm2 : mask.val < 15)
    (u v : Fin (4 * (k + l))) (e : Fin (2 * (4 * (k + l))))
    (hstep : SameUndirEdge u v
      ((FGraphAlg k l p q (by omega) hl hkl hp hq).ends e).1
      ((FGraphAlg k l p q (by omega) hl hkl hp hq).ends e).2) :
    let G' := FGraphAlg (k + 2) l p q (by omega) hl (by omega) hp hq
    let blk := spliceStep hk hl hkl hp hq a mask u e
    ∀ (idx : Nat) (hidx : idx < blk.length),
      let cur := blk[idx]
      let nxtV := if h' : idx + 1 < blk.length then blk[idx + 1].1 else shiftVert k l a v
      SameUndirEdge cur.1 nxtV (G'.ends cur.2).1 (G'.ends cur.2).2 := by
  intro G' blk
  by_cases hcut : isCutA k l a e = true
  · rcases (isCutA_iff k l a e).mp hcut with ⟨x, rfl⟩
    have hcutEnds := cutA_ends hk hl hkl hp hq a x
    dsimp only at hcutEnds
    have hrok := routeOk_all mask hm1 hm2 x
    unfold routeOk at hrok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrok
    rcases hrok with ⟨⟨⟨⟨hlen2, hhead⟩, hlast⟩, hlt8⟩, hpairs⟩
    have hget0_of_head : ∀ (ls : List Nat) (v : Nat) (h : ls.head? = some v) (hl0 : 0 < ls.length),
        ls[0]'hl0 = v := by
      intro ls v h hl0; cases ls with | nil => simp at hl0 | cons z zs => simp at h; exact h
    have hys0 : (twoLayerRoute mask x.val)[0]'(by omega) = x.val :=
      hget0_of_head _ _ hhead (by omega)
    have hyslast : (twoLayerRoute mask x.val)[(twoLayerRoute mask x.val).length - 1]'(by omega) = 4 + x.val := by
      have hne : twoLayerRoute mask x.val ≠ [] := by intro h; rw [h] at hlen2; simp at hlen2
      have hgl := List.getLast?_eq_some_getLast hne
      rw [hgl] at hlast
      have h1 := Option.some.inj hlast
      rw [List.getLast_eq_getElem] at h1
      exact h1
    by_cases hdir : u = ((FGraphAlg k l p q (by omega) hl hkl hp hq).ends (arcOneId (l := l) a x)).1
    · have hv : v = ((FGraphAlg k l p q (by omega) hl hkl hp hq).ends (arcOneId (l := l) a x)).2 := by
        rcases hstep with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exfalso
          exact (FGraphAlg k l p q (by omega) hl hkl hp hq).no_loops (arcOneId (l := l) a x) (hdir.symm.trans h1)
      have hblk := spliceStep_eq_fwd hk hl hkl hp hq a mask u x hdir
      have hE1 : SameUndirEdge (shiftVert k l a u) (decodeNewVert k l hl a ⟨x.val, by have := x.isLt; omega⟩)
          (G'.ends (entryEdge k l a x)).1 (G'.ends (entryEdge k l a x)).2 := by
        rw [hdir]; exact undirOfEq hcutEnds.1.symm
      have hE2 : SameUndirEdge (decodeNewVert k l hl a ⟨4 + x.val, by have := x.isLt; omega⟩) (shiftVert k l a v)
          (G'.ends (exitEdge k l a x)).1 (G'.ends (exitEdge k l a x)).2 := by
        rw [hv]; exact undirOfEq hcutEnds.2.symm
      have hrb := routeBlk_chain hk hl hkl hp hq a (shiftVert k l a u) (shiftVert k l a v)
        (entryEdge k l a x) (exitEdge k l a x) (twoLayerRoute mask x.val)
        ⟨x.val, by have := x.isLt; omega⟩ ⟨4 + x.val, by have := x.isLt; omega⟩
        hlen2 hys0 hyslast hlt8 hpairs hE1 hE2
      intro idx hidx
      have htr : ∀ (L₁ L₂ : List (Fin (4 * (k + 2 + l)) × Fin (2 * (4 * (k + 2 + l))))),
          L₁ = L₂ →
          (∀ (hL₂ : idx < L₂.length), SameUndirEdge (L₂[idx]'hL₂).1 (if h' : idx + 1 < L₂.length then (L₂[idx + 1]'h').1 else shiftVert k l a v) (G'.ends (L₂[idx]'hL₂).2).1 (G'.ends (L₂[idx]'hL₂).2).2) →
          (∀ (hL₁ : idx < L₁.length), SameUndirEdge (L₁[idx]'hL₁).1 (if h' : idx + 1 < L₁.length then (L₁[idx + 1]'h').1 else shiftVert k l a v) (G'.ends (L₁[idx]'hL₁).2).1 (G'.ends (L₁[idx]'hL₁).2).2) := by
        rintro _ _ rfl h; exact h
      exact htr blk _ hblk (hrb idx) hidx
    · have huv : u = ((FGraphAlg k l p q (by omega) hl hkl hp hq).ends (arcOneId (l := l) a x)).2 ∧
                 v = ((FGraphAlg k l p q (by omega) hl hkl hp hq).ends (arcOneId (l := l) a x)).1 := by
        rcases hstep with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact False.elim (hdir h1)
        · exact ⟨h1, h2⟩
      have hblk := spliceStep_eq_bwd hk hl hkl hp hq a mask u x hdir
      have hrevLen : (twoLayerRoute mask x.val).reverse.length = (twoLayerRoute mask x.val).length :=
        List.length_reverse
      have hry0 : (twoLayerRoute mask x.val).reverse[0]'(by omega) = 4 + x.val := by
        rw [List.getElem_reverse]
        simpa [Nat.sub_zero] using hyslast
      have hrylast : (twoLayerRoute mask x.val).reverse[(twoLayerRoute mask x.val).reverse.length - 1]'(by omega) = x.val := by
        rw [List.getElem_reverse]
        have h0 : (twoLayerRoute mask x.val).length - 1 - ((twoLayerRoute mask x.val).reverse.length - 1) = 0 := by omega
        simpa [h0] using hys0
      have hry_lt8 : ∀ z ∈ (twoLayerRoute mask x.val).reverse, z < 8 := fun z hz =>
        hlt8 z (List.mem_reverse.mp hz)
      have hry_pairs : ∀ pr ∈ routePairs (twoLayerRoute mask x.val).reverse,
          normPair pr.1 pr.2 = tbRequiredEdge (normPairToFin12 pr.1 pr.2) := by
        intro pr hpr
        rw [routePairs_reverse] at hpr
        rcases List.mem_map.mp hpr with ⟨uv, huv', rfl⟩
        have hok := hpairs uv (List.mem_reverse.mp huv')
        simpa [normPair_comm uv.2 uv.1, normPairToFin12] using hok
      have hE1 : SameUndirEdge (shiftVert k l a u) (decodeNewVert k l hl a ⟨4 + x.val, by have := x.isLt; omega⟩)
          (G'.ends (exitEdge k l a x)).1 (G'.ends (exitEdge k l a x)).2 := by
        rw [huv.1]; exact SameUndirEdge.symm_pair (undirOfEq hcutEnds.2.symm)
      have hE2 : SameUndirEdge (decodeNewVert k l hl a ⟨x.val, by have := x.isLt; omega⟩) (shiftVert k l a v)
          (G'.ends (entryEdge k l a x)).1 (G'.ends (entryEdge k l a x)).2 := by
        rw [huv.2]; exact SameUndirEdge.symm_pair (undirOfEq hcutEnds.1.symm)
      have hrb := routeBlk_chain hk hl hkl hp hq a (shiftVert k l a u) (shiftVert k l a v)
        (exitEdge k l a x) (entryEdge k l a x) (twoLayerRoute mask x.val).reverse
        ⟨4 + x.val, by have := x.isLt; omega⟩ ⟨x.val, by have := x.isLt; omega⟩
        (by omega) hry0 hrylast hry_lt8 hry_pairs hE1 hE2
      intro idx hidx
      have htr : ∀ (L₁ L₂ : List (Fin (4 * (k + 2 + l)) × Fin (2 * (4 * (k + 2 + l))))),
          L₁ = L₂ →
          (∀ (hL₂ : idx < L₂.length), SameUndirEdge (L₂[idx]'hL₂).1 (if h' : idx + 1 < L₂.length then (L₂[idx + 1]'h').1 else shiftVert k l a v) (G'.ends (L₂[idx]'hL₂).2).1 (G'.ends (L₂[idx]'hL₂).2).2) →
          (∀ (hL₁ : idx < L₁.length), SameUndirEdge (L₁[idx]'hL₁).1 (if h' : idx + 1 < L₁.length then (L₁[idx + 1]'h').1 else shiftVert k l a v) (G'.ends (L₁[idx]'hL₁).2).1 (G'.ends (L₁[idx]'hL₁).2).2) := by
        rintro _ _ rfl h; exact h
      exact htr blk _ hblk (hrb idx) hidx

  · have hnc : isCutA k l a e = false := Bool.eq_false_iff.mpr hcut
    have hblk : blk = [(shiftVert k l a u, shiftEdge k l a e)] :=
      spliceStep_eq_noncut hk hl hkl hp hq a mask u e hnc
    intro idx hidx
    have hgen : ∀ (L : List (Fin (4 * (k + 2 + l)) × Fin (2 * (4 * (k + 2 + l))))),
        L = [(shiftVert k l a u, shiftEdge k l a e)] → ∀ (hL : idx < L.length),
        SameUndirEdge (L[idx]'hL).1 (if h' : idx + 1 < L.length then (L[idx + 1]'h').1 else shiftVert k l a v)
          (G'.ends (L[idx]'hL).2).1 (G'.ends (L[idx]'hL).2).2 := by
      rintro _ rfl hL
      have hidx0 : idx = 0 := by simp at hL; omega
      subst hidx0
      simp only [List.length_singleton, Nat.zero_add, Nat.lt_irrefl, ↓reduceDIte, List.getElem_cons_zero]
      dsimp only [G']
      rw [shiftEdge_ends hk hl hkl hp hq a e hnc]
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg (shiftVert k l a) h1, congrArg (shiftVert k l a) h2⟩
      · exact Or.inr ⟨congrArg (shiftVert k l a) h1, congrArg (shiftVert k l a) h2⟩
    exact hgen blk hblk hidx
private theorem list_len_pos {γ : Type} (ls : List γ) (h : ls ≠ []) : 0 < ls.length := by
  cases ls with
  | nil => exact False.elim (h rfl)
  | cons _ _ => simp

private theorem flatMap_chain {α β : Type} {N : Nat} (hN : 0 < N)
    (P : α → α → β → Prop)
    (blk : Fin N → List (α × β))
    (headVal : Fin N → α)
    (hhead : ∀ i, (blk i).head?.map Prod.fst = some (headVal i))
    (hstep : ∀ (i : Fin N) (idx : Nat) (hidx : idx < (blk i).length),
      let cur := (blk i)[idx]
      let nxt := if h' : idx + 1 < (blk i).length then (blk i)[idx + 1].1 else headVal (cycNext hN i)
      P cur.1 nxt cur.2) :
    let flat := (List.finRange N).flatMap blk
    ∀ (t : Nat) (ht : t < flat.length),
      P (flat[t]'ht).1 (flat[(t + 1) % flat.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le t) ht))).1 (flat[t]'ht).2 := by
  intro flat
  have hne : ∀ i, blk i ≠ [] := by
    intro i h; have := hhead i; rw [h] at this; simp at this
  have hfirst : ∀ i, ((blk i)[0]'(list_len_pos _ (hne i))).1 = headVal i := by
    intro i
    have haux : ∀ (l : List (α × β)) (h : l ≠ []), l.head?.map Prod.fst = some (headVal i) →
        (l[0]'(list_len_pos l h)).1 = headVal i := by
      intro l h hh
      cases l with
      | nil => exact False.elim (h rfl)
      | cons x xs => simp at hh; exact hh
    exact haux (blk i) (hne i) (hhead i)
  have hfr : List.finRange N = ⟨0, hN⟩ :: (List.finRange N).tail := by
    have h0 : (List.finRange N)[0]'(by simp [hN]) = ⟨0, hN⟩ := List.getElem_finRange (by simp [hN])
    have haux : ∀ (l : List (Fin N)) (hl : 0 < l.length), l[0]'hl = ⟨0, hN⟩ → l = ⟨0, hN⟩ :: l.tail := by
      intro l hl heq
      cases l with
      | nil => simp at hl
      | cons z zs => simp only [List.getElem_cons_zero] at heq; subst heq; rfl
    exact haux (List.finRange N) (by simp [hN]) h0
  have hflat_pos : 0 < flat.length := by
    have hpos : 0 < (blk ⟨0, hN⟩).length := list_len_pos _ (hne _)
    show 0 < ((List.finRange N).flatMap blk).length
    rw [hfr, List.flatMap_cons, List.length_append]; omega
  have hflat_head0 : (flat[0]'hflat_pos).1 = headVal ⟨0, hN⟩ := by
    have hpos : 0 < (blk ⟨0, hN⟩).length := list_len_pos _ (hne _)
    have heq_f : flat = blk ⟨0, hN⟩ ++ (List.finRange N).tail.flatMap blk := by
      have htmp : (List.finRange N).flatMap blk = (⟨0, hN⟩ :: (List.finRange N).tail).flatMap blk :=
        congrArg (fun l => l.flatMap blk) hfr
      exact htmp
    have hget_eq : ∀ {l₁ l₂ : List (α × β)} (heq : l₁ = l₂) (h1 : 0 < l₁.length),
        l₁[0]'h1 = l₂[0]'(heq ▸ h1) := by rintro _ _ rfl _; rfl
    have h0 : flat[0]'hflat_pos = (blk ⟨0, hN⟩ ++ (List.finRange N).tail.flatMap blk)[0]'(by rw [← heq_f]; exact hflat_pos) :=
      hget_eq heq_f hflat_pos
    rw [h0, List.getElem_append_left hpos]
    exact hfirst ⟨0, hN⟩
  have hgen : ∀ (xs : List (Fin N)) (nextAfter : α),
      (∀ (j : Nat) (hj : j < xs.length) (idx : Nat) (hidx : idx < (blk xs[j]).length),
          P ((blk xs[j])[idx]'hidx).1
            (if h' : idx + 1 < (blk xs[j]).length then ((blk xs[j])[idx + 1]'h').1
             else if hj1 : j + 1 < xs.length then headVal xs[j + 1] else nextAfter)
            ((blk xs[j])[idx]'hidx).2) →
      ∀ (t : Nat) (ht : t < (xs.flatMap blk).length),
        let fl := xs.flatMap blk
        let nxt := if ht1 : t + 1 < fl.length then (fl[t + 1]'ht1).1 else nextAfter
        P (fl[t]'ht).1 nxt (fl[t]'ht).2 := by
    intro xs nextAfter hxs
    induction xs with
    | nil => intro t ht; simp at ht
    | cons x xs ih =>
      intro t ht
      have ht' : t < (blk x).length + (xs.flatMap blk).length := by
        simpa only [List.flatMap_cons, List.length_append] using ht
      have hfl_eq : (x :: xs).flatMap blk = blk x ++ xs.flatMap blk := List.flatMap_cons
      by_cases htx : t < (blk x).length
      · have h0 := hxs 0 (by simp) t htx
        dsimp only at h0 ⊢
        simp only [List.getElem_cons_zero] at h0
        have hcur : ((x :: xs).flatMap blk)[t]'ht = (blk x)[t]'htx := by
          have : ((x :: xs).flatMap blk)[t]'ht = (blk x ++ xs.flatMap blk)[t]'(by simpa [hfl_eq] using ht) := by
            simp only [hfl_eq]
          rw [this, List.getElem_append_left htx]
        rw [hcur]
        by_cases htx1 : t + 1 < (blk x).length
        · have htot1 : t + 1 < ((x :: xs).flatMap blk).length := by simp [hfl_eq]; omega
          simp only [htx1, ↓reduceDIte] at h0
          simp only [htot1, ↓reduceDIte]
          have hnxt : ((x :: xs).flatMap blk)[t + 1]'htot1 = (blk x)[t + 1]'htx1 := by
            have : ((x :: xs).flatMap blk)[t + 1]'htot1 = (blk x ++ xs.flatMap blk)[t + 1]'(by simpa [hfl_eq] using htot1) := by
              simp only [hfl_eq]
            rw [this, List.getElem_append_left htx1]
          rw [hnxt]
          exact h0
        · simp only [htx1, ↓reduceDIte] at h0
          cases xs with
          | nil =>
            have hnot1 : ¬ (t + 1 < ([x].flatMap blk).length) := by simp [hfl_eq]; omega
            have hnot2 : ¬ (0 + 1 < ([x] : List (Fin N)).length) := by simp
            simp only [hnot1, ↓reduceDIte]
            simp only [hnot2, ↓reduceDIte] at h0
            exact h0
          | cons y ys =>
            have hpos_y : 0 < (blk y).length := list_len_pos _ (hne y)
            have htot1 : t + 1 < ((x :: y :: ys).flatMap blk).length := by
              simp only [List.flatMap_cons, List.length_append]; omega
            have hlen2 : 0 + 1 < (x :: y :: ys).length := by simp
            simp only [htot1, ↓reduceDIte]
            simp only [hlen2, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero] at h0
            have hnxt : (((x :: y :: ys).flatMap blk)[t + 1]'htot1).1 = headVal y := by
              have h1 : ((x :: y :: ys).flatMap blk)[t + 1]'htot1 =
                  (blk x ++ (blk y ++ ys.flatMap blk))[t + 1]'(by simp; omega) := by
                simp only [List.flatMap_cons]
              rw [h1, List.getElem_append_right (by omega)]
              have hsub0 : t + 1 - (blk x).length = 0 := by omega
              have h2 : (blk y ++ ys.flatMap blk)[t + 1 - (blk x).length]'(by simp; omega) =
                  (blk y ++ ys.flatMap blk)[0]'(by simp; omega) := by congr 1
              rw [h2, List.getElem_append_left hpos_y]
              exact hfirst y
            rw [hnxt]
            exact h0
      · have htsub : t - (blk x).length < (xs.flatMap blk).length := by omega
        have hxs' : ∀ (j : Nat) (hj : j < xs.length) (idx : Nat) (hidx : idx < (blk xs[j]).length),
            P ((blk xs[j])[idx]'hidx).1
              (if h' : idx + 1 < (blk xs[j]).length then ((blk xs[j])[idx + 1]'h').1
               else if hj1 : j + 1 < xs.length then headVal xs[j + 1] else nextAfter)
              ((blk xs[j])[idx]'hidx).2 := by
          intro j hj idx hidx
          have := hxs (j + 1) (by simp [hj]) idx (by simpa only [List.getElem_cons_succ] using hidx)
          simp only [List.getElem_cons_succ, List.length_cons, Nat.add_lt_add_iff_right] at this
          exact this
        have hrec := ih hxs' (t - (blk x).length) htsub
        dsimp only at hrec ⊢
        have hcur : ((x :: xs).flatMap blk)[t]'ht = (xs.flatMap blk)[t - (blk x).length]'htsub := by
          have : ((x :: xs).flatMap blk)[t]'ht = (blk x ++ xs.flatMap blk)[t]'(by simpa [hfl_eq] using ht) := by
            simp only [hfl_eq]
          rw [this, List.getElem_append_right (by omega)]
        rw [hcur]
        by_cases ht1 : t + 1 < ((x :: xs).flatMap blk).length
        · have ht1' : t - (blk x).length + 1 < (xs.flatMap blk).length := by simp only [hfl_eq, List.length_append] at ht1; omega
          simp only [ht1, ↓reduceDIte]
          simp only [ht1', ↓reduceDIte] at hrec
          have hnxt : ((x :: xs).flatMap blk)[t + 1]'ht1 = (xs.flatMap blk)[t - (blk x).length + 1]'ht1' := by
            have h1 : ((x :: xs).flatMap blk)[t + 1]'ht1 = (blk x ++ xs.flatMap blk)[t + 1]'(by simpa [hfl_eq] using ht1) := by
              simp only [hfl_eq]
            rw [h1, List.getElem_append_right (by omega)]
            congr 1; omega
          rw [hnxt]
          exact hrec
        · have ht1' : ¬ (t - (blk x).length + 1 < (xs.flatMap blk).length) := by simp only [hfl_eq, List.length_append] at ht1; omega
          simp only [ht1, ↓reduceDIte]
          simp only [ht1', ↓reduceDIte] at hrec
          exact hrec
  intro t ht
  have happlied := hgen (List.finRange N) (headVal ⟨0, hN⟩) (by
    intro j hj idx hidx
    have hfrj : (List.finRange N)[j] = ⟨j, by simp at hj; exact hj⟩ := List.getElem_finRange hj
    have hcn : (if hj1 : j + 1 < (List.finRange N).length then
        headVal (List.finRange N)[j + 1] else headVal ⟨0, hN⟩) =
        headVal (cycNext hN ⟨j, by simp at hj; exact hj⟩) := by
      by_cases hj1 : j + 1 < (List.finRange N).length
      · simp only [hj1, ↓reduceDIte, List.getElem_finRange]
        congr 1; apply Fin.ext; unfold cycNext; simp at hj1; simp [Nat.mod_eq_of_lt hj1]
      · simp only [hj1, ↓reduceDIte]
        congr 1; apply Fin.ext; unfold cycNext; simp at hj hj1
        have : j + 1 = N := by omega
        simp [this]
    have hgoal_rw : ∀ (u : Fin N), u = ⟨j, by simp at hj; exact hj⟩ →
        ∀ (hu : idx < (blk u).length),
        P ((blk u)[idx]'hu).1
          (if h' : idx + 1 < (blk u).length then ((blk u)[idx + 1]'h').1
           else (if hj1 : j + 1 < (List.finRange N).length then headVal (List.finRange N)[j + 1] else headVal ⟨0, hN⟩))
          ((blk u)[idx]'hu).2 := by
      rintro _ rfl hu
      rw [hcn]
      exact hstep ⟨j, by simp at hj; exact hj⟩ idx hu
    exact hgoal_rw _ hfrj hidx) t ht
  dsimp only at happlied
  change P (flat[t]'ht).1 (if ht1 : t + 1 < flat.length then (flat[t + 1]'ht1).1 else headVal ⟨0, hN⟩) (flat[t]'ht).2 at happlied
  by_cases ht1 : t + 1 < flat.length
  · simp only [ht1, ↓reduceDIte] at happlied
    have hmod : (t + 1) % flat.length = t + 1 := Nat.mod_eq_of_lt ht1
    have hget : flat[(t + 1) % flat.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le t) ht)) =
        flat[t + 1]'ht1 := by congr 1
    rw [hget]
    exact happlied
  · simp only [ht1, ↓reduceDIte] at happlied
    have hmod : (t + 1) % flat.length = 0 := by
      have : t + 1 = flat.length := by omega
      rw [this, Nat.mod_self]
    have hget : (flat[(t + 1) % flat.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le t) ht))).1 =
        headVal ⟨0, hN⟩ := by
      have htmp : flat[(t + 1) % flat.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le t) ht)) =
          flat[0]'hflat_pos := by congr 1
      rw [htmp]; exact hflat_head0
    rw [hget]
    exact happlied

/-! ### Part 3: Clean Counting Lemmas via `spliceStep_eq_fwd/bwd/noncut` -/

private theorem spliceStep_count_newVert {k l p q : Nat}
    (hk : 3 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (a : Fin k) (mask : Fin 16) (hm1 : 0 < mask.val) (hm2 : mask.val < 15)
    (u : Fin (4 * (k + l))) (e : Fin (2 * (4 * (k + l)))) (y : Fin 8) :
    countList (decodeNewVert k l hl a y) ((spliceStep hk hl hkl hp hq a mask u e).map Prod.fst) =
      if hcut : isCutA k l a e = true then
        let x : Fin 4 := ⟨e.val - (4 * (k + l) + 4 * a.val), by
          unfold isCutA at hcut; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcut; omega⟩
        countList y.val (twoLayerRoute mask x.val)
      else 0 := by
  have hmap_fst_pairs : ∀ (ls : List Nat), 2 ≤ ls.length →
      (∀ z ∈ ls, z < 8) →
      ∀ (lastVal : Nat) (hlastV : ls.getLast? = some lastVal) (hlastLt : lastVal < 8),
      ((routePairs ls).map (fun pr =>
        decodeNewVert k l hl a ⟨pr.1 % 8, Nat.mod_lt _ (by decide)⟩) ++
        [decodeNewVert k l hl a ⟨lastVal, hlastLt⟩]) =
      ls.map (fun z => decodeNewVert k l hl a ⟨z % 8, Nat.mod_lt _ (by decide)⟩) := by
    intro ls hls hlt lastVal hlv hllt
    induction ls with
    | nil => simp at hls
    | cons a1 t ih =>
      cases t with
      | nil => simp at hls
      | cons a2 r =>
        cases r with
        | nil =>
          simp only [routePairs, List.drop_one, List.tail_cons, List.zip_cons_cons,
                     List.zip_nil_right, List.map_cons, List.map_nil, List.cons_append,
                     List.nil_append]
          simp at hlv
          subst hlv
          have ha2 : a2 < 8 := hlt a2 (by simp)
          exact congrArg (fun u => [decodeNewVert k l hl a ⟨a1 % 8, Nat.mod_lt _ (by decide)⟩, decodeNewVert k l hl a u]) (Fin.ext (by dsimp only; omega))
        | cons a3 r' =>
          have h1 : routePairs (a1 :: a2 :: a3 :: r') = (a1, a2) :: routePairs (a2 :: a3 :: r') := rfl
          rw [h1, List.map_cons, List.cons_append]
          simp only [List.map_cons]
          congr 1
          exact ih (by simp) (fun z hz => hlt z (List.mem_cons_of_mem _ hz)) (by simpa using hlv)
  have hcount_decode : ∀ (ls : List Nat), (∀ z ∈ ls, z < 8) →
      countList (decodeNewVert k l hl a y)
        (ls.map (fun z => decodeNewVert k l hl a ⟨z % 8, Nat.mod_lt _ (by decide)⟩)) =
      countList y.val ls := by
    intro ls hlt
    induction ls with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.map_cons, countList, ih (fun w hw => hlt w (List.mem_cons_of_mem _ hw))]
      have hz : z < 8 := hlt z (by simp)
      have hiff : decodeNewVert k l hl a ⟨z % 8, Nat.mod_lt _ (by decide)⟩ = decodeNewVert k l hl a y ↔
          z = y.val := by
        constructor
        · intro heq; have h1 := congrArg Fin.val (decodeNewVert_inj k l hl a heq); dsimp only at h1; omega
        · intro heq; congr 1; exact Fin.ext (by dsimp only; omega)
      by_cases hzy : z = y.val
      · have h1 := hiff.mpr hzy; rw [h1]; simp only [hzy, ↓reduceIte]
      · simp [hzy, show decodeNewVert k l hl a ⟨z % 8, Nat.mod_lt _ (by decide)⟩ ≠ decodeNewVert k l hl a y from fun h => hzy (hiff.mp h)]
  by_cases hcut : isCutA k l a e = true
  · rcases (isCutA_iff k l a e).mp hcut with ⟨x, rfl⟩
    have hx_val : (arcOneId (k := k) (l := l) a x).val - (4 * (k + l) + 4 * a.val) = x.val := by
      unfold arcOneId; dsimp only; omega
    simp only [hcut, ↓reduceDIte, hx_val]
    have hrok := routeOk_all mask hm1 hm2 x
    unfold routeOk at hrok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrok
    rcases hrok with ⟨⟨⟨⟨hlen2, hhead⟩, hlast⟩, hlt8⟩, _⟩
    by_cases hdir : u = ((FGraphAlg k l p q (by omega) hl hkl hp hq).ends (arcOneId (l := l) a x)).1
    · rw [spliceStep_eq_fwd hk hl hkl hp hq a mask u x hdir]
      simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def, countList, shiftVert_ne_decodeNewVert, ↓reduceIte, Nat.zero_add]
      rw [hmap_fst_pairs (twoLayerRoute mask x.val) hlen2 hlt8 (4 + x.val) hlast (by have := x.isLt; omega)]
      exact hcount_decode _ hlt8
    · rw [spliceStep_eq_bwd hk hl hkl hp hq a mask u x hdir]
      simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def, countList, shiftVert_ne_decodeNewVert, ↓reduceIte, Nat.zero_add]
      have hlt8_rev : ∀ z ∈ (twoLayerRoute mask x.val).reverse, z < 8 :=
        fun z hz => hlt8 z (List.mem_reverse.mp hz)
      have hlast_rev : (twoLayerRoute mask x.val).reverse.getLast? = some x.val := by
        cases hys : twoLayerRoute mask x.val with
        | nil => rw [hys] at hlen2; simp at hlen2
        | cons z zs => rw [hys] at hhead; simp at hhead; subst hhead; simp [List.reverse_cons]
      rw [hmap_fst_pairs (twoLayerRoute mask x.val).reverse (by simp; omega) hlt8_rev x.val hlast_rev (by have := x.isLt; omega)]
      rw [hcount_decode _ hlt8_rev, countList_reverse]

  · have hnc : isCutA k l a e = false := Bool.eq_false_iff.mpr hcut
    rw [spliceStep_eq_noncut hk hl hkl hp hq a mask u e hnc]
    simp only [hnc, Bool.false_eq_true, ↓reduceDIte, List.map_cons, List.map_nil, countList,
               shiftVert_ne_decodeNewVert, ↓reduceIte, Nat.add_zero]
private theorem spliceStep_count_oldVert {k l p q : Nat}
    (hk : 3 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (a : Fin k) (mask : Fin 16)
    (u : Fin (4 * (k + l))) (e : Fin (2 * (4 * (k + l)))) (u0 : Fin (4 * (k + l))) :
    countList (shiftVert k l a u0) ((spliceStep hk hl hkl hp hq a mask u e).map Prod.fst) =
      if u = u0 then 1 else 0 := by
  have hiff : shiftVert k l a u = shiftVert k l a u0 ↔ u = u0 :=
    ⟨fun h => shiftVert_inj k l a h, fun h => congrArg (shiftVert k l a) h⟩
  have htail : (if shiftVert k l a u = shiftVert k l a u0 then 1 else 0) = if u = u0 then 1 else 0 := by
    by_cases hu : u = u0
    · simp [hu]
    · simp [hu, show shiftVert k l a u ≠ shiftVert k l a u0 from fun h => hu (hiff.mp h)]
  cases hcut : isCutA k l a e
  · rw [spliceStep_eq_noncut hk hl hkl hp hq a mask u e hcut]
    simp only [List.map_singleton, countList, Nat.add_zero]
    exact htail
  · rcases (isCutA_iff k l a e).mp hcut with ⟨x, rfl⟩
    by_cases hdir : u = ((FGraphAlg k l p q (by omega) hl hkl hp hq).ends (arcOneId (l := l) a x)).1
    · rw [spliceStep_eq_fwd hk hl hkl hp hq a mask u x hdir]
      simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def, countList, countList_append,
                 (shiftVert_ne_decodeNewVert k l hl a u0 _).symm, ↓reduceIte, Nat.add_zero]
      have hz := countList_map_disjoint (fun pr : Nat × Nat => decodeNewVert k l hl a ⟨pr.1 % 8, Nat.mod_lt _ (by decide)⟩) (shiftVert k l a u0) (routePairs (twoLayerRoute mask x.val)) (fun _ => (shiftVert_ne_decodeNewVert k l hl a u0 _).symm)
      rw [hz, Nat.add_zero]
      exact htail
    · rw [spliceStep_eq_bwd hk hl hkl hp hq a mask u x hdir]
      simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def, countList, countList_append,
                 (shiftVert_ne_decodeNewVert k l hl a u0 _).symm, ↓reduceIte, Nat.add_zero]
      have hz := countList_map_disjoint (fun pr : Nat × Nat => decodeNewVert k l hl a ⟨pr.1 % 8, Nat.mod_lt _ (by decide)⟩) (shiftVert k l a u0) (routePairs (twoLayerRoute mask x.val).reverse) (fun _ => (shiftVert_ne_decodeNewVert k l hl a u0 _).symm)
      rw [hz, Nat.add_zero]
      exact htail

private theorem spliceStep_count_shiftEdge {k l p q : Nat}
    (hk : 3 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (a : Fin k) (mask : Fin 16)
    (u : Fin (4 * (k + l))) (e e0 : Fin (2 * (4 * (k + l))))
    (hnc0 : isCutA k l a e0 = false) :
    countList (shiftEdge k l a e0) ((spliceStep hk hl hkl hp hq a mask u e).map Prod.snd) =
      if e = e0 then 1 else 0 := by
  have hd := edge_partition_disjoint k l hl a
  cases hcut : isCutA k l a e
  · rw [spliceStep_eq_noncut hk hl hkl hp hq a mask u e hcut]
    simp only [List.map_singleton, countList, Nat.add_zero]
    by_cases he : e = e0
    · simp [he]
    · simp [he, show shiftEdge k l a e ≠ shiftEdge k l a e0 from fun h => he (shiftEdge_inj_noncut k l hl a hcut hnc0 h)]
  · have hne : e ≠ e0 := by intro h; subst h; rw [hcut] at hnc0; cases hnc0
    simp only [hne, ↓reduceIte]
    rcases (isCutA_iff k l a e).mp hcut with ⟨x, rfl⟩
    by_cases hdir : u = ((FGraphAlg k l p q (by omega) hl hkl hp hq).ends (arcOneId (l := l) a x)).1
    · rw [spliceStep_eq_fwd hk hl hkl hp hq a mask u x hdir]
      simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def, countList, countList_append,
                 (hd.1 e0 hnc0 x).symm, (hd.2.1 e0 hnc0 x).symm, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      exact countList_map_disjoint _ _ _ (fun _ => (hd.2.2.1 e0 hnc0 _).symm)
    · rw [spliceStep_eq_bwd hk hl hkl hp hq a mask u x hdir]
      simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def, countList, countList_append,
                 (hd.1 e0 hnc0 x).symm, (hd.2.1 e0 hnc0 x).symm, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      exact countList_map_disjoint _ _ _ (fun _ => (hd.2.2.1 e0 hnc0 _).symm)

private theorem spliceStep_count_entryEdge {k l p q : Nat}
    (hk : 3 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (a : Fin k) (mask : Fin 16)
    (u : Fin (4 * (k + l))) (e : Fin (2 * (4 * (k + l)))) (x0 : Fin 4) :
    countList (entryEdge k l a x0) ((spliceStep hk hl hkl hp hq a mask u e).map Prod.snd) =
      if e = arcOneId (l := l) a x0 then 1 else 0 := by
  have hd := edge_partition_disjoint k l hl a
  cases hcut : isCutA k l a e
  · rw [spliceStep_eq_noncut hk hl hkl hp hq a mask u e hcut]
    have hne : e ≠ arcOneId (l := l) a x0 := by
      intro h; have := (isCutA_iff k l a e).mpr ⟨x0, h⟩; rw [hcut] at this; cases this
    simp only [hne, ↓reduceIte, List.map_singleton, countList, hd.1 e hcut x0]
  · rcases (isCutA_iff k l a e).mp hcut with ⟨x, rfl⟩
    have hiff : arcOneId (k := k) (l := l) a x = arcOneId (l := l) a x0 ↔ x = x0 := by
      constructor
      · intro h; have hv := congrArg Fin.val h; unfold arcOneId at hv; dsimp only at hv; exact Fin.ext (by omega)
      · intro h; rw [h]
    have htail : (if entryEdge k l a x = entryEdge k l a x0 then 1 else 0) =
        if arcOneId (k := k) (l := l) a x = arcOneId (l := l) a x0 then 1 else 0 := by
      by_cases hx : x = x0
      · simp [hx]
      · simp [show arcOneId (k := k) (l := l) a x ≠ arcOneId (l := l) a x0 from fun h => hx (hiff.mp h),
              show entryEdge k l a x ≠ entryEdge k l a x0 from fun h => hx (hd.2.2.2.2.2.2.1 h)]
    by_cases hdir : u = ((FGraphAlg k l p q (by omega) hl hkl hp hq).ends (arcOneId (l := l) a x)).1
    · rw [spliceStep_eq_fwd hk hl hkl hp hq a mask u x hdir]
      simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def, countList, countList_append,
                 (hd.2.2.2.1 x0 x).symm, ↓reduceIte, Nat.add_zero]
      have hz := countList_map_disjoint (fun pr : Nat × Nat => gadgetEdge k l a (normPairToFin12 pr.1 pr.2)) (entryEdge k l a x0) (routePairs (twoLayerRoute mask x.val)) (fun _ => (hd.2.2.2.2.1 x0 _).symm)
      rw [hz, Nat.add_zero]
      exact htail
    · rw [spliceStep_eq_bwd hk hl hkl hp hq a mask u x hdir]
      simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def, countList, countList_append,
                 (hd.2.2.2.1 x0 x).symm, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      have hz := countList_map_disjoint (fun pr : Nat × Nat => gadgetEdge k l a (normPairToFin12 pr.1 pr.2)) (entryEdge k l a x0) (routePairs (twoLayerRoute mask x.val).reverse) (fun _ => (hd.2.2.2.2.1 x0 _).symm)
      rw [hz, Nat.zero_add]
      exact htail

private theorem spliceStep_count_exitEdge {k l p q : Nat}
    (hk : 3 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (a : Fin k) (mask : Fin 16)
    (u : Fin (4 * (k + l))) (e : Fin (2 * (4 * (k + l)))) (x0 : Fin 4) :
    countList (exitEdge k l a x0) ((spliceStep hk hl hkl hp hq a mask u e).map Prod.snd) =
      if e = arcOneId (l := l) a x0 then 1 else 0 := by
  have hd := edge_partition_disjoint k l hl a
  cases hcut : isCutA k l a e
  · rw [spliceStep_eq_noncut hk hl hkl hp hq a mask u e hcut]
    have hne : e ≠ arcOneId (l := l) a x0 := by
      intro h; have := (isCutA_iff k l a e).mpr ⟨x0, h⟩; rw [hcut] at this; cases this
    simp only [hne, ↓reduceIte, List.map_singleton, countList, hd.2.1 e hcut x0]
  · rcases (isCutA_iff k l a e).mp hcut with ⟨x, rfl⟩
    have hiff : arcOneId (k := k) (l := l) a x = arcOneId (l := l) a x0 ↔ x = x0 := by
      constructor
      · intro h; have hv := congrArg Fin.val h; unfold arcOneId at hv; dsimp only at hv; exact Fin.ext (by omega)
      · intro h; rw [h]
    have htail : (if exitEdge k l a x = exitEdge k l a x0 then 1 else 0) =
        if arcOneId (k := k) (l := l) a x = arcOneId (l := l) a x0 then 1 else 0 := by
      by_cases hx : x = x0
      · simp [hx]
      · simp [show arcOneId (k := k) (l := l) a x ≠ arcOneId (l := l) a x0 from fun h => hx (hiff.mp h),
              show exitEdge k l a x ≠ exitEdge k l a x0 from fun h => hx (hd.2.2.2.2.2.2.2.1 h)]
    by_cases hdir : u = ((FGraphAlg k l p q (by omega) hl hkl hp hq).ends (arcOneId (l := l) a x)).1
    · rw [spliceStep_eq_fwd hk hl hkl hp hq a mask u x hdir]
      simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def, countList, countList_append,
                 hd.2.2.2.1 x x0, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      have hz := countList_map_disjoint (fun pr : Nat × Nat => gadgetEdge k l a (normPairToFin12 pr.1 pr.2)) (exitEdge k l a x0) (routePairs (twoLayerRoute mask x.val)) (fun _ => (hd.2.2.2.2.2.1 x0 _).symm)
      rw [hz, Nat.zero_add]
      exact htail
    · rw [spliceStep_eq_bwd hk hl hkl hp hq a mask u x hdir]
      simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def, countList, countList_append,
                 hd.2.2.2.1 x x0, ↓reduceIte, Nat.add_zero]
      have hz := countList_map_disjoint (fun pr : Nat × Nat => gadgetEdge k l a (normPairToFin12 pr.1 pr.2)) (exitEdge k l a x0) (routePairs (twoLayerRoute mask x.val).reverse) (fun _ => (hd.2.2.2.2.2.1 x0 _).symm)
      rw [hz, Nat.add_zero]
      exact htail

private theorem spliceStep_count_gadgetEdge {k l p q : Nat}
    (hk : 3 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (a : Fin k) (mask : Fin 16) (hm1 : 0 < mask.val) (hm2 : mask.val < 15)
    (u : Fin (4 * (k + l))) (e : Fin (2 * (4 * (k + l)))) (g : Fin 12) :
    countList (gadgetEdge k l a g) ((spliceStep hk hl hkl hp hq a mask u e).map Prod.snd) =
      if hcut : isCutA k l a e = true then
        let x : Fin 4 := ⟨e.val - (4 * (k + l) + 4 * a.val), by
          unfold isCutA at hcut; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcut; omega⟩
        countList (tbRequiredEdge g) ((routePairs (twoLayerRoute mask x.val)).map (fun pr => normPair pr.1 pr.2))
      else 0 := by
  have hd := edge_partition_disjoint k l hl a
  have hcount_pairs : ∀ (ps : List (Nat × Nat)),
      (∀ pr ∈ ps, normPair pr.1 pr.2 = tbRequiredEdge (normPairToFin12 pr.1 pr.2)) →
      countList (gadgetEdge k l a g)
        (ps.map (fun pr => gadgetEdge k l a (normPairToFin12 pr.1 pr.2))) =
      countList (tbRequiredEdge g) (ps.map (fun pr => normPair pr.1 pr.2)) := by
    intro ps hps
    induction ps with
    | nil => rfl
    | cons pr prs ih =>
      simp only [List.map_cons, countList, ih (fun z hz => hps z (List.mem_cons_of_mem _ hz))]
      have hok := hps pr (by simp)
      have hiff : gadgetEdge k l a (normPairToFin12 pr.1 pr.2) = gadgetEdge k l a g ↔
          normPair pr.1 pr.2 = tbRequiredEdge g := by
        constructor
        · intro h; rw [hok, hd.2.2.2.2.2.2.2.2 h]
        · intro h; congr 1
          have h1 := congrArg (fun p : Nat × Nat => normPairToFin12 p.1 p.2) (hok.symm.trans h)
          exact (normPairToFin12_tbRequired _).symm.trans (h1.trans (normPairToFin12_tbRequired g))
      by_cases heq : normPair pr.1 pr.2 = tbRequiredEdge g
      · simp [heq, hiff.mpr heq]
      · simp [heq, show gadgetEdge k l a (normPairToFin12 pr.1 pr.2) ≠ gadgetEdge k l a g from fun h => heq (hiff.mp h)]
  by_cases hcut : isCutA k l a e = true
  · rcases (isCutA_iff k l a e).mp hcut with ⟨x, rfl⟩
    have hx_val : (arcOneId (k := k) (l := l) a x).val - (4 * (k + l) + 4 * a.val) = x.val := by
      unfold arcOneId; dsimp only; omega
    simp only [hcut, ↓reduceDIte, hx_val]
    have hrok := routeOk_all mask hm1 hm2 x
    unfold routeOk at hrok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrok
    have hpairs := hrok.2
    by_cases hdir : u = ((FGraphAlg k l p q (by omega) hl hkl hp hq).ends (arcOneId (l := l) a x)).1
    · rw [spliceStep_eq_fwd hk hl hkl hp hq a mask u x hdir]
      simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def, countList, countList_append,
                 hd.2.2.2.2.1 x g, hd.2.2.2.2.2.1 x g, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      exact hcount_pairs _ hpairs
    · rw [spliceStep_eq_bwd hk hl hkl hp hq a mask u x hdir]
      simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def, countList, countList_append,
                 hd.2.2.2.2.1 x g, hd.2.2.2.2.2.1 x g, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      rw [routePairs_reverse]
      have hpairs_rev : ∀ pr ∈ (routePairs (twoLayerRoute mask x.val)).reverse.map (fun p => (p.2, p.1)),
          normPair pr.1 pr.2 = tbRequiredEdge (normPairToFin12 pr.1 pr.2) := by
        intro pr hpr
        rcases List.mem_map.mp hpr with ⟨uv, huv, rfl⟩
        have hok := hpairs uv (List.mem_reverse.mp huv)
        simpa [normPair_comm uv.2 uv.1, normPairToFin12] using hok
      rw [hcount_pairs _ hpairs_rev, List.map_map]
      have hcomm : (fun pr : Nat × Nat => normPair pr.1 pr.2) ∘ (fun pr : Nat × Nat => (pr.2, pr.1)) =
          fun pr : Nat × Nat => normPair pr.1 pr.2 := by
        funext pr; exact normPair_comm pr.2 pr.1
      rw [hcomm, List.map_reverse, countList_reverse]

  · have hnc : isCutA k l a e = false := Bool.eq_false_iff.mpr hcut
    rw [spliceStep_eq_noncut hk hl hkl hp hq a mask u e hnc]
    simp only [hnc, Bool.false_eq_true, ↓reduceDIte, List.map_cons, List.map_nil, countList, hd.2.2.1 e hnc g, ↓reduceIte, Nat.add_zero]
/-! ### Part 4: `fgraph_insert_two` and `fgraph_all` -/

private theorem fin4_cases : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
private theorem fin2_cases : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
private theorem fin15_bits : ∀ z : Fin 4, ((15 / 2 ^ z.val) % 2 == 1) = true := by decide

theorem fgraph_insert_two {k l p q : Nat}
    (hk : 3 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (h : HasEdgeIdTwoDecomp (FGraphAlg k l p q (by omega) hl hkl hp hq)) :
    HasEdgeIdTwoDecomp (FGraphAlg (k + 2) l p q (by omega) hl (by omega) hp hq) := by
  classical
  rcases h with ⟨w⟩
  obtain ⟨a, ha0, ha1⟩ := mixed_cut_exists (by omega) hl hkl hp hq hk w
  let N := 4 * (k + l)
  let N' := 4 * (k + 2 + l)
  have hNpos : 0 < N := by omega
  let isRed : Fin 4 → Bool := fun x => decide (∃ i : Fin N, w.edges 0 i = arcOneId (l := l) a x)
  let maskVal : Nat :=
    (if isRed 0 then 1 else 0) + (if isRed 1 then 2 else 0) +
    (if isRed 2 then 4 else 0) + (if isRed 3 then 8 else 0)
  have hmaskLt : maskVal < 16 := by
    dsimp only [maskVal]; split <;> split <;> split <;> split <;> omega
  let mask : Fin 16 := ⟨maskVal, hmaskLt⟩
  have hbit : ∀ x : Fin 4, ((mask.val / (2 ^ x.val)) % 2 == 1) = isRed x := by
    intro x
    rcases fin4_cases x with rfl | rfl | rfl | rfl <;>
    · dsimp only [mask, maskVal]
      cases isRed 0 <;> cases isRed 1 <;> cases isRed 2 <;> cases isRed 3 <;> decide
  have hm1 : 0 < mask.val := by
    rcases ha0 with ⟨i, x, hx⟩
    have hr : isRed x = true := by simp only [isRed, decide_eq_true_eq]; exact ⟨i, hx⟩
    have hb := hbit x
    rw [hr] at hb
    have hmod : (mask.val / 2 ^ x.val) % 2 = 1 := of_decide_eq_true hb
    apply Classical.byContradiction
    intro h0
    have hz : mask.val = 0 := by omega
    rw [hz] at hmod; simp at hmod
  have hm2 : mask.val < 15 := by
    rcases ha1 with ⟨i, x, hx⟩
    have hnr : isRed x = false := by
      simp only [isRed, decide_eq_false_iff_not]
      rintro ⟨j, hj⟩
      exact w.edge_disjoint j i (hj.trans hx.symm)
    have hb := hbit x
    rw [hnr] at hb
    apply Classical.byContradiction
    intro hge
    have h15 : mask.val = 15 := by omega
    rw [h15, fin15_bits x] at hb
    cases hb
  have hcert := two_layer_certificates mask hm1 hm2
  let blk (c : Fin 2) (i : Fin N) :=
    spliceStep hk hl hkl hp hq a mask (w.verts c i) (w.edges c i)
  let flat (c : Fin 2) := (List.finRange N).flatMap (blk c)
  have hcutOwner : ∀ x : Fin 4,
      (isRed x = true → ∃ i : Fin N, w.edges 0 i = arcOneId (l := l) a x ∧
        ∀ j, w.edges 0 j = arcOneId (l := l) a x → j = i) ∧
      (isRed x = false → (∀ j, w.edges 0 j ≠ arcOneId (l := l) a x) ∧
        ∃ i : Fin N, w.edges 1 i = arcOneId (l := l) a x ∧
          ∀ j, w.edges 1 j = arcOneId (l := l) a x → j = i) := by
    intro x
    constructor
    · intro hr
      simp only [isRed, decide_eq_true_eq] at hr
      rcases hr with ⟨i, hi⟩
      exact ⟨i, hi, fun j hj => (w.is_ham 0).edges_inj (hj.trans hi.symm)⟩
    · intro hnr
      simp only [isRed, decide_eq_false_iff_not] at hnr
      have h0 : ∀ j, w.edges 0 j ≠ arcOneId (l := l) a x := fun j hj => hnr ⟨j, hj⟩
      rcases w.edge_cover (arcOneId (l := l) a x) with ⟨c, i, hi⟩
      rcases fin2_cases c with rfl | rfl
      · exact False.elim (h0 i hi)
      · exact ⟨h0, i, hi, fun j hj => (w.is_ham 1).edges_inj (hj.trans hi.symm)⟩
  have hfin4_sum : ∀ (g : Fin 4 → Nat), sumList ((List.finRange 4).map g) = g 0 + g 1 + g 2 + g 3 := by
    intro g; simp [List.finRange, sumList]; omega
  have hswap4 : ∀ (f : Fin N → Fin 4 → Nat),
      sumList ((List.finRange N).map (fun i => sumList ((List.finRange 4).map (f i)))) =
      sumList ((List.finRange 4).map (fun x => sumList ((List.finRange N).map (fun i => f i x)))) := by
    intro f
    simp only [hfin4_sum]
    rw [sumList_map_add, sumList_map_add, sumList_map_add]
  have hconstMul : ∀ (p : Fin N → Prop) [DecidablePred p] (K : Nat),
      sumList ((List.finRange N).map (fun i => if p i then K else 0)) =
      K * sumList ((List.finRange N).map (fun i => if p i then 1 else 0)) := by
    intro p _ K
    have hgen : ∀ (ls : List (Fin N)),
        sumList (ls.map (fun i => if p i then K else 0)) =
        K * sumList (ls.map (fun i => if p i then 1 else 0)) := by
      intro ls
      induction ls with
      | nil => simp [sumList]
      | cons z zs ih =>
        simp only [List.map_cons, sumList, ih, Nat.mul_add]
        by_cases hz : p z <;> simp [hz]
    exact hgen _
  have harcNe : ∀ x₁ x₂ : Fin 4, x₁ ≠ x₂ →
      arcOneId (k := k) (l := l) a x₁ ≠ arcOneId (k := k) (l := l) a x₂ := by
    intro x₁ x₂ hne heq'
    have hv := congrArg Fin.val heq'; unfold arcOneId at hv; dsimp only at hv
    exact hne (Fin.ext (by omega))
  -- 1. Vertex counts
  have hvertCount : ∀ (c : Fin 2) (v' : Fin N'), countList v' ((flat c).map Prod.fst) = 1 := by
    intro c v'
    have hmap_flat : (flat c).map Prod.fst =
        (List.finRange N).flatMap (fun i => (blk c i).map Prod.fst) := List.map_flatMap
    rw [hmap_flat, countList_flatMap]
    rcases vert_partition k l hl a v' with ⟨u0, rfl⟩ | ⟨y, rfl⟩
    · have hmap_eq : (List.finRange N).map (fun i => countList (shiftVert k l a u0) ((blk c i).map Prod.fst)) =
          (List.finRange N).map (fun i => if w.verts c i = u0 then 1 else 0) := by
        congr 1; funext i; exact spliceStep_count_oldVert hk hl hkl hp hq a mask _ _ u0
      rw [hmap_eq]
      rcases (w.is_ham c).verts_bij.2 u0 with ⟨i0, hi0⟩
      exact sumList_map_ite_unique (fun i => w.verts c i = u0) i0 hi0
        (fun i hi => (w.is_ham c).verts_bij.1 i i0 (hi.trans hi0.symm))
    · let bCol : Bool := decide (c = 0)
      have hsplitX : ∀ i : Fin N,
          countList (decodeNewVert k l hl a y) ((blk c i).map Prod.fst) =
          sumList ((List.finRange 4).map (fun x =>
            if w.edges c i = arcOneId (l := l) a x then countList y.val (twoLayerRoute mask x.val) else 0)) := by
        intro i
        rw [spliceStep_count_newVert hk hl hkl hp hq a mask hm1 hm2 _ _ y]
        by_cases hcut : isCutA k l a (w.edges c i) = true
        · simp only [hcut, ↓reduceDIte]
          rcases (isCutA_iff k l a _).mp hcut with ⟨x0, hx0⟩
          have hsub : (w.edges c i).val - (4 * (k + l) + 4 * a.val) = x0.val := by
            rw [hx0]; unfold arcOneId; dsimp only; omega
          rw [hsub]
          simp only [hfin4_sum, hx0]
          rcases fin4_cases x0 with rfl | rfl | rfl | rfl <;> simp [harcNe]
        · have hnc : isCutA k l a (w.edges c i) = false := Bool.eq_false_iff.mpr hcut
          simp only [hnc, Bool.false_eq_true, ↓reduceDIte]
          have hne : ∀ x : Fin 4, w.edges c i ≠ arcOneId (l := l) a x := by
            intro x hx; exact hcut ((isCutA_iff k l a _).mpr ⟨x, hx⟩)
          have hmap0 : (List.finRange 4).map (fun x =>
              if w.edges c i = arcOneId (l := l) a x then countList y.val (twoLayerRoute mask x.val) else 0) =
              (List.finRange 4).map (fun _ => 0) := by
            congr 1; funext x; simp [hne x]
          rw [hmap0, sumList_map_zero]
      have hmap_eq : (List.finRange N).map (fun i => countList (decodeNewVert k l hl a y) ((blk c i).map Prod.fst)) =
          (List.finRange N).map (fun i => sumList ((List.finRange 4).map (fun x =>
            if w.edges c i = arcOneId (l := l) a x then countList y.val (twoLayerRoute mask x.val) else 0))) := by
        congr 1; funext i; exact hsplitX i
      rw [hmap_eq, hswap4]
      have hinner : ∀ x : Fin 4,
          sumList ((List.finRange N).map (fun i =>
            if w.edges c i = arcOneId (l := l) a x then countList y.val (twoLayerRoute mask x.val) else 0)) =
          if isRed x == bCol then countList y.val (twoLayerRoute mask x.val) else 0 := by
        intro x
        rw [hconstMul]
        rcases fin2_cases c with rfl | rfl
        · change _ = if isRed x == true then _ else 0
          cases hr : isRed x
          · have hno := (hcutOwner x).2 hr |>.1
            have hmap0 : (List.finRange N).map (fun i => if w.edges 0 i = arcOneId (l := l) a x then 1 else 0) =
                (List.finRange N).map (fun _ => 0) := by congr 1; funext i; simp [hno i]
            rw [hmap0, sumList_map_zero]; simp
          · rcases (hcutOwner x).1 hr with ⟨i0, hi0, huniq⟩
            rw [sumList_map_ite_unique _ i0 hi0 huniq]; simp
        · change _ = if isRed x == false then _ else 0
          cases hr : isRed x
          · rcases (hcutOwner x).2 hr |>.2 with ⟨i0, hi0, huniq⟩
            rw [sumList_map_ite_unique _ i0 hi0 huniq]; simp
          · rcases (hcutOwner x).1 hr with ⟨i0, hi0, _⟩
            have hno : ∀ j, w.edges 1 j ≠ arcOneId (l := l) a x := fun j hj =>
              w.edge_disjoint i0 j (hi0.trans hj.symm)
            have hmap0 : (List.finRange N).map (fun i => if w.edges 1 i = arcOneId (l := l) a x then 1 else 0) =
                (List.finRange N).map (fun _ => 0) := by congr 1; funext i; simp [hno i]
            rw [hmap0, sumList_map_zero]; simp
      have hmap_in : (List.finRange 4).map (fun x => sumList ((List.finRange N).map (fun i =>
            if w.edges c i = arcOneId (l := l) a x then countList y.val (twoLayerRoute mask x.val) else 0))) =
          (List.finRange 4).map (fun x => if isRed x == bCol then countList y.val (twoLayerRoute mask x.val) else 0) := by
        congr 1; funext x; exact hinner x
      rw [hmap_in]
      have hcertY := (hcert.2.1 bCol).2 y
      rw [← countList_eq_list_count] at hcertY
      unfold tbRoutedVertices at hcertY
      rw [countList_flatMap] at hcertY
      have hmatch : sumList ((List.finRange 4).map (fun x =>
            if isRed x == bCol then countList y.val (twoLayerRoute mask x.val) else 0)) =
          sumList (((List.range 4).filter (fun x => (((mask.val / (2 ^ x)) % 2 == 1) == bCol))).map
            (fun x => countList y.val (twoLayerRoute mask x))) := by
        have h0 : ((mask.val / 2 ^ 0) % 2 == 1) = isRed 0 := hbit 0
        have h1 : ((mask.val / 2 ^ 1) % 2 == 1) = isRed 1 := hbit 1
        have h2 : ((mask.val / 2 ^ 2) % 2 == 1) = isRed 2 := hbit 2
        have h3 : ((mask.val / 2 ^ 3) % 2 == 1) = isRed 3 := hbit 3
        have hv0 : (0 : Fin 4).val = 0 := rfl
        have hv1 : (1 : Fin 4).val = 1 := rfl
        have hv2 : (2 : Fin 4).val = 2 := rfl
        have hv3 : (3 : Fin 4).val = 3 := rfl
        simp only [hfin4_sum, hv0, hv1, hv2, hv3, List.range_succ, List.range_zero, List.nil_append,
                   List.cons_append, List.filter_cons, List.filter_nil]
        rw [h0, h1, h2, h3]
        cases isRed 0 <;> cases isRed 1 <;> cases isRed 2 <;> cases isRed 3 <;> cases bCol <;>
          simp [sumList] <;> omega
      rw [hmatch, hcertY]
  -- 2. Length of `flat c` is `N'`
  have hlenFlat : ∀ c : Fin 2, (flat c).length = N' := by
    intro c
    have h := sumList_count_eq_length ((flat c).map Prod.fst) (hvertCount c)
    simpa [List.length_map] using h
  -- 3. Edge counts
  have hedgeCount : ∀ e' : Fin (2 * N'),
      countList e' ((flat 0).map Prod.snd ++ (flat 1).map Prod.snd) = 1 := by
    intro e'
    rw [countList_append]
    have hmap_e : ∀ c : Fin 2, (flat c).map Prod.snd =
        (List.finRange N).flatMap (fun i => (blk c i).map Prod.snd) := fun _ => List.map_flatMap
    rw [hmap_e 0, hmap_e 1, countList_flatMap, countList_flatMap]
    have huniqueEdgeSum : ∀ (target : Fin (2 * N)),
        sumList ((List.finRange N).map (fun i => if w.edges 0 i = target then 1 else 0)) +
        sumList ((List.finRange N).map (fun i => if w.edges 1 i = target then 1 else 0)) = 1 := by
      intro target
      rcases w.edge_cover target with ⟨c0, i0, hi0⟩
      rcases fin2_cases c0 with rfl | rfl
      · have h0 := sumList_map_ite_unique (fun i => w.edges 0 i = target) i0 hi0
          (fun i hi => (w.is_ham 0).edges_inj (hi.trans hi0.symm))
        have h1 : (List.finRange N).map (fun i => if w.edges 1 i = target then 1 else 0) =
            (List.finRange N).map (fun _ => 0) := by
          congr 1; funext i; simp [show w.edges 1 i ≠ target from fun h => w.edge_disjoint i0 i (hi0.trans h.symm)]
        rw [h0, h1, sumList_map_zero]
      · have h1 := sumList_map_ite_unique (fun i => w.edges 1 i = target) i0 hi0
          (fun i hi => (w.is_ham 1).edges_inj (hi.trans hi0.symm))
        have h0 : (List.finRange N).map (fun i => if w.edges 0 i = target then 1 else 0) =
            (List.finRange N).map (fun _ => 0) := by
          congr 1; funext i; simp [show w.edges 0 i ≠ target from fun h => w.edge_disjoint i i0 (h.trans hi0.symm)]
        rw [h0, h1, sumList_map_zero]
    rcases edge_partition_cover k l hl hkl a e' with ⟨e0, hnc0, rfl⟩ | ⟨x0, rfl⟩ | ⟨x0, rfl⟩ | ⟨g, rfl⟩
    · have hmeq : ∀ c, (List.finRange N).map (fun i => countList (shiftEdge k l a e0) ((blk c i).map Prod.snd)) =
          (List.finRange N).map (fun i => if w.edges c i = e0 then 1 else 0) := by
        intro c; congr 1; funext i; exact spliceStep_count_shiftEdge hk hl hkl hp hq a mask _ _ e0 hnc0
      rw [hmeq 0, hmeq 1]; exact huniqueEdgeSum e0
    · have hmeq : ∀ c, (List.finRange N).map (fun i => countList (entryEdge k l a x0) ((blk c i).map Prod.snd)) =
          (List.finRange N).map (fun i => if w.edges c i = arcOneId (l := l) a x0 then 1 else 0) := by
        intro c; congr 1; funext i; exact spliceStep_count_entryEdge hk hl hkl hp hq a mask _ _ x0
      rw [hmeq 0, hmeq 1]; exact huniqueEdgeSum (arcOneId (l := l) a x0)
    · have hmeq : ∀ c, (List.finRange N).map (fun i => countList (exitEdge k l a x0) ((blk c i).map Prod.snd)) =
          (List.finRange N).map (fun i => if w.edges c i = arcOneId (l := l) a x0 then 1 else 0) := by
        intro c; congr 1; funext i; exact spliceStep_count_exitEdge hk hl hkl hp hq a mask _ _ x0
      rw [hmeq 0, hmeq 1]; exact huniqueEdgeSum (arcOneId (l := l) a x0)
    · let contrib (x : Fin 4) : Nat :=
        countList (tbRequiredEdge g) ((routePairs (twoLayerRoute mask x.val)).map (fun pr => normPair pr.1 pr.2))
      have hsplitG : ∀ c i,
          countList (gadgetEdge k l a g) ((blk c i).map Prod.snd) =
          sumList ((List.finRange 4).map (fun x =>
            if w.edges c i = arcOneId (l := l) a x then contrib x else 0)) := by
        intro c i
        rw [spliceStep_count_gadgetEdge hk hl hkl hp hq a mask hm1 hm2 _ _ g]
        by_cases hcut : isCutA k l a (w.edges c i) = true
        · simp only [hcut, ↓reduceDIte]
          rcases (isCutA_iff k l a _).mp hcut with ⟨x0, hx0⟩
          have hsub : (w.edges c i).val - (4 * (k + l) + 4 * a.val) = x0.val := by
            rw [hx0]; unfold arcOneId; dsimp only; omega
          rw [hsub]
          simp only [hfin4_sum, hx0]
          rcases fin4_cases x0 with rfl | rfl | rfl | rfl <;> simp [harcNe, contrib]
        · have hnc : isCutA k l a (w.edges c i) = false := Bool.eq_false_iff.mpr hcut
          simp only [hnc, Bool.false_eq_true, ↓reduceDIte]
          have hne : ∀ x : Fin 4, w.edges c i ≠ arcOneId (l := l) a x := by
            intro x hx; exact hcut ((isCutA_iff k l a _).mpr ⟨x, hx⟩)
          have hmap0 : (List.finRange 4).map (fun x =>
              if w.edges c i = arcOneId (l := l) a x then contrib x else 0) =
              (List.finRange 4).map (fun _ => 0) := by
            congr 1; funext x; simp [hne x]
          rw [hmap0, sumList_map_zero]
      have hmeq : ∀ c, (List.finRange N).map (fun i => countList (gadgetEdge k l a g) ((blk c i).map Prod.snd)) =
          (List.finRange N).map (fun i => sumList ((List.finRange 4).map (fun x =>
            if w.edges c i = arcOneId (l := l) a x then contrib x else 0))) := by
        intro c; congr 1; funext i; exact hsplitG c i
      rw [hmeq 0, hmeq 1, hswap4, hswap4, ← sumList_map_add]
      have hpair_sum : ∀ x : Fin 4,
          sumList ((List.finRange N).map (fun i => if w.edges 0 i = arcOneId (l := l) a x then contrib x else 0)) +
          sumList ((List.finRange N).map (fun i => if w.edges 1 i = arcOneId (l := l) a x then contrib x else 0)) =
          contrib x := by
        intro x
        rw [hconstMul (fun i => w.edges 0 i = arcOneId (l := l) a x) (contrib x),
            hconstMul (fun i => w.edges 1 i = arcOneId (l := l) a x) (contrib x),
            ← Nat.mul_add, huniqueEdgeSum (arcOneId (l := l) a x), Nat.mul_one]
      have htot : (List.finRange 4).map (fun x =>
            sumList ((List.finRange N).map (fun i => if w.edges 0 i = arcOneId (l := l) a x then contrib x else 0)) +
            sumList ((List.finRange N).map (fun i => if w.edges 1 i = arcOneId (l := l) a x then contrib x else 0))) =
          (List.finRange 4).map contrib := by
        congr 1; funext x; exact hpair_sum x
      rw [htot]
      have hcertG := hcert.2.2.2 g
      rw [← countList_eq_list_count] at hcertG
      unfold tbRoutedEdges at hcertG
      rw [countList_flatMap] at hcertG
      have hmatch : sumList ((List.finRange 4).map contrib) =
          sumList ((List.range 4).map (fun x =>
            countList (tbRequiredEdge g)
              (((twoLayerRoute mask x).zip ((twoLayerRoute mask x).drop 1)).map
                (fun uv => if uv.1 ≤ uv.2 then uv else (uv.2, uv.1))))) := by
        have hv0 : (0 : Fin 4).val = 0 := rfl
        have hv1 : (1 : Fin 4).val = 1 := rfl
        have hv2 : (2 : Fin 4).val = 2 := rfl
        have hv3 : (3 : Fin 4).val = 3 := rfl
        have hpair_eta : (fun pr : Nat × Nat => if pr.1 ≤ pr.2 then (pr.1, pr.2) else (pr.2, pr.1)) =
            (fun uv : Nat × Nat => if uv.1 ≤ uv.2 then uv else (uv.2, uv.1)) := by
          funext ⟨a1, b1⟩; rfl
        simp only [hfin4_sum, contrib, hv0, hv1, hv2, hv3, List.range_succ, List.range_zero,
                   List.nil_append, List.cons_append, List.map_cons, List.map_nil,
                   sumList, routePairs, normPair, hpair_eta]
        omega
      rw [hmatch, hcertG]
  -- 4. Assemble `EdgeIdTwoDecomp`
  let verts' (c : Fin 2) (t : Fin N') : Fin N' :=
    ((flat c)[t.val]'(by rw [hlenFlat c]; exact t.isLt)).1
  let edges' (c : Fin 2) (t : Fin N') : Fin (2 * N') :=
    ((flat c)[t.val]'(by rw [hlenFlat c]; exact t.isLt)).2
  refine ⟨{
    n_ge_three := by omega
    verts := verts'
    edges := edges'
    is_ham := fun c => {
      n_ge_three := by omega
      verts_bij := by
        constructor
        · intro i j hij
          have hij' : ((flat c).map Prod.fst)[i.val]'(by rw [List.length_map, hlenFlat c]; exact i.isLt) =
              ((flat c).map Prod.fst)[j.val]'(by rw [List.length_map, hlenFlat c]; exact j.isLt) := by
            simpa only [List.getElem_map] using hij
          have hle : ∀ a, countList a ((flat c).map Prod.fst) ≤ 1 := fun a => by
            rw [hvertCount c a]; exact Nat.le_refl 1
          exact Fin.ext (list_getElem_inj_of_count_le_one ((flat c).map Prod.fst) hle
            (by rw [List.length_map, hlenFlat c]; exact i.isLt)
            (by rw [List.length_map, hlenFlat c]; exact j.isLt) hij')
        · intro y
          have hpos : 0 < countList y ((flat c).map Prod.fst) := by rw [hvertCount c y]; decide
          have hmem := (countList_pos_iff_mem y _).mp hpos
          rcases (list_mem_iff_exists_getElem y _).mp hmem with ⟨i, hi, heq⟩
          have hilt : i < N' := by rw [List.length_map, hlenFlat c] at hi; exact hi
          refine ⟨⟨i, hilt⟩, ?_⟩
          simpa only [verts', List.getElem_map] using heq
      edges_inj := by
        intro i j hij
        have hle : ∀ e', countList e' ((flat c).map Prod.snd) ≤ 1 := by
          intro e'
          have htot := hedgeCount e'
          rw [countList_append] at htot
          rcases fin2_cases c with rfl | rfl <;> omega
        have hij' : ((flat c).map Prod.snd)[i.val]'(by rw [List.length_map, hlenFlat c]; exact i.isLt) =
            ((flat c).map Prod.snd)[j.val]'(by rw [List.length_map, hlenFlat c]; exact j.isLt) := by
          simpa only [List.getElem_map] using hij
        exact Fin.ext (list_getElem_inj_of_count_le_one ((flat c).map Prod.snd) hle
          (by rw [List.length_map, hlenFlat c]; exact i.isLt)
          (by rw [List.length_map, hlenFlat c]; exact j.isLt) hij')
      step_ends := fun t => by
        have hch := flatMap_chain hNpos
          (fun v1 v2 e' => SameUndirEdge v1 v2
            ((FGraphAlg (k + 2) l p q (by omega) hl (by omega) hp hq).ends e').1
            ((FGraphAlg (k + 2) l p q (by omega) hl (by omega) hp hq).ends e').2)
          (blk c) (fun i => shiftVert k l a (w.verts c i))
          (fun i => spliceStep_head hk hl hkl hp hq a mask _ _)
          (fun i idx hidx => spliceStep_chain hk hl hkl hp hq a mask hm1 hm2 _ _ _ ((w.is_ham c).step_ends i) idx hidx)
          t.val (by rw [hlenFlat c]; exact t.isLt)
        have hlen := hlenFlat c
        have hmod : (t.val + 1) % (flat c).length = (cycNext (by omega : 0 < N') t).val := by
          unfold cycNext; simp [hlen]
        have hget : (flat c)[(t.val + 1) % (flat c).length]'(Nat.mod_lt _ (by omega)) =
            (flat c)[(cycNext (by omega : 0 < N') t).val]'(by rw [hlen]; exact (cycNext _ t).isLt) := by
          congr 1
        change SameUndirEdge (verts' c t)
          ((flat c)[(t.val + 1) % (flat c).length]'(Nat.mod_lt _ (by omega))).1
          ((FGraphAlg (k + 2) l p q (by omega) hl (by omega) hp hq).ends (edges' c t)).1
          ((FGraphAlg (k + 2) l p q (by omega) hl (by omega) hp hq).ends (edges' c t)).2 at hch
        rw [hget] at hch
        exact hch
    }
    edge_disjoint := fun i j hij => by
      have h0 : 1 ≤ countList (edges' 0 i) ((flat 0).map Prod.snd) := by
        have := countList_getElem_ge_one ((flat 0).map Prod.snd) i.val (by rw [List.length_map, hlenFlat 0]; exact i.isLt)
        simpa only [List.getElem_map, edges'] using this
      have h1 : 1 ≤ countList (edges' 0 i) ((flat 1).map Prod.snd) := by
        have hraw := countList_getElem_ge_one ((flat 1).map Prod.snd) j.val (by rw [List.length_map, hlenFlat 1]; exact j.isLt)
        rw [List.getElem_map] at hraw
        have hraw' : 1 ≤ countList (edges' 1 j) ((flat 1).map Prod.snd) := hraw
        have hij' : edges' 0 i = edges' 1 j := hij
        rwa [← hij'] at hraw'
      have htot := hedgeCount (edges' 0 i)
      rw [countList_append] at htot
      omega
    edge_cover := fun e' => by
      have hpos : 0 < countList e' ((flat 0).map Prod.snd ++ (flat 1).map Prod.snd) := by
        rw [hedgeCount e']; decide
      have hmem := (countList_pos_iff_mem e' _).mp hpos
      rcases List.mem_append.mp hmem with h0 | h1
      · rcases (list_mem_iff_exists_getElem e' _).mp h0 with ⟨i, hi, heq⟩
        have hilt : i < N' := by rw [List.length_map, hlenFlat 0] at hi; exact hi
        exact ⟨0, ⟨i, hilt⟩, by simpa only [edges', List.getElem_map] using heq⟩
      · rcases (list_mem_iff_exists_getElem e' _).mp h1 with ⟨i, hi, heq⟩
        have hilt : i < N' := by rw [List.length_map, hlenFlat 1] at hi; exact hi
        exact ⟨1, ⟨i, hilt⟩, by simpa only [edges', List.getElem_map] using heq⟩
  }⟩

theorem fgraph_all (k l p q : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l)
    (hp : p < 4) (hq : q < 4) :
    HasEdgeIdTwoDecomp (FGraphAlg k l p q hk hl hkl hp hq) := by
  let P (i j : Nat) : Prop :=
    ∀ (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : 5 ≤ i + j) (p' q' : Nat) (hp' : p' < 4) (hq' : q' < 4),
      HasEdgeIdTwoDecomp (FGraphAlg i j p' q' hi hj hij hp' hq')
  exact arc_length_induction P
    (fun i j hseed _ _ _ p' q' hp' hq' => seed_to_alg hseed hp' hq')
    (fun i j hij hi hj hsum p' q' hp' hq' =>
      fgraph_arc_swap hj hi (by omega) hq' hp' (hij hj hi (by omega) q' p' hq' hp'))
    (fun i j hi hj hsum hij _ _ _ p' q' hp' hq' =>
      fgraph_insert_two hi hj hsum hp' hq' (hij (by omega) hj hsum p' q' hp' hq'))
    k l hk hl hkl hk hl hkl p q hp hq

end AlspachSixReg
