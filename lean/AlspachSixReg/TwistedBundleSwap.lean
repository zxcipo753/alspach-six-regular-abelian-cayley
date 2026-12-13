import AlspachSixReg.SpecGate
import AlspachSixReg.Reflection
import AlspachSixReg.BundleSeeds
import AlspachSixReg.TwistedBundle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace AlspachSixReg

/-! ### Part 1: Swapping arcs `(k, l; p, q) ↔ (l, k; q, p)` -/

theorem undirOfEq {n : Nat} {a b c d : Fin n} (h : (a, b) = (c, d)) :
    SameUndirEdge a b c d := by
  cases h
  exact SameUndirEdge.refl a b

private def swapFibre (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) (f : Fin (k + l)) : Fin (l + k) :=
  if h0 : f.val < 2 then ⟨f.val, by have := f.isLt; omega⟩
  else if h1 : f.val < k + 1 then ⟨f.val + l - 1, by have := f.isLt; omega⟩
  else ⟨f.val + 1 - k, by have := f.isLt; omega⟩

private theorem swapFibre_val (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) (f : Fin (k + l)) :
    (swapFibre k l hk hl f).val =
      if f.val < 2 then f.val
      else if f.val < k + 1 then f.val + l - 1
      else f.val + 1 - k := by
  unfold swapFibre
  by_cases h0 : f.val < 2
  · simp only [h0, ↓reduceDIte, ↓reduceIte]
  · by_cases h1 : f.val < k + 1
    · simp only [h0, h1, ↓reduceDIte, ↓reduceIte]
    · simp only [h0, h1, ↓reduceDIte, ↓reduceIte]

private theorem swapFibre_invol (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) (f : Fin (k + l)) :
    swapFibre l k hl hk (swapFibre k l hk hl f) = f := by
  apply Fin.ext
  have hf := f.isLt
  rw [swapFibre_val, swapFibre_val]
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem swapFibre_ge_two (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (f : Fin (k + l)) (hf2 : 2 ≤ f.val) : 2 ≤ (swapFibre k l hk hl f).val := by
  have hf := f.isLt
  rw [swapFibre_val]
  split
  · omega
  · split <;> omega

private def swapVert (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) (v : Fin (4 * (k + l))) :
    Fin (4 * (l + k)) :=
  tbPack (swapFibre k l hk hl ⟨v.val / 4, by have := v.isLt; omega⟩) (tbLow v.val)

private theorem swapVert_pack (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (f : Fin (k + l)) (x : Fin 4) :
    swapVert k l hk hl (tbPack f x) = tbPack (swapFibre k l hk hl f) x := by
  have hf := f.isLt
  have hx := x.isLt
  apply Fin.ext
  unfold swapVert tbPack tbLow
  dsimp only
  have hdiv : (4 * f.val + x.val) / 4 = f.val := by omega
  have hmod : (4 * f.val + x.val) % 4 = x.val := by omega
  have hfeq : (⟨(4 * f.val + x.val) / 4, by omega⟩ : Fin (k + l)) = f := Fin.ext hdiv
  rw [hfeq, hmod]

private theorem swapVert_invol (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) (v : Fin (4 * (k + l))) :
    swapVert l k hl hk (swapVert k l hk hl v) = v := by
  have hv_lt := v.isLt
  have hv : v = tbPack ⟨v.val / 4, by omega⟩ (tbLow v.val) := by
    apply Fin.ext
    change v.val = 4 * (v.val / 4) + v.val % 4
    omega
  rw [hv, swapVert_pack, swapVert_pack, swapFibre_invol]

private theorem swapVert_bij (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    IsBijective (swapVert k l hk hl) := by
  constructor
  · intro u v huv
    have h := congrArg (swapVert l k hl hk) huv
    rw [swapVert_invol, swapVert_invol] at h
    exact h
  · intro y
    exact ⟨swapVert l k hl hk y, swapVert_invol l k hl hk y⟩

private def swapEdge (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (e : Fin (2 * (4 * (k + l)))) : Fin (2 * (4 * (l + k))) :=
  if h0 : e.val < 8 then ⟨e.val, by have := e.isLt; omega⟩
  else if h1 : e.val < 4 * (k + l) then
    ⟨4 * (swapFibre k l hk hl ⟨e.val / 4, by omega⟩).val + e.val % 4, by
      have hs := (swapFibre k l hk hl ⟨e.val / 4, by omega⟩).isLt
      omega⟩
  else if h2 : e.val < 4 * (k + l) + 4 * k then
    ⟨4 * (l + k) + 4 * l + (e.val - 4 * (k + l)), by have := e.isLt; omega⟩
  else
    ⟨4 * (l + k) + (e.val - (4 * (k + l) + 4 * k)), by have := e.isLt; omega⟩

private theorem swapEdge_val (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (e : Fin (2 * (4 * (k + l)))) :
    (swapEdge k l hk hl e).val =
      if e.val < 8 then e.val
      else if h1 : e.val < 4 * (k + l) then
        4 * (swapFibre k l hk hl ⟨e.val / 4, by omega⟩).val + e.val % 4
      else if e.val < 4 * (k + l) + 4 * k then
        4 * (l + k) + 4 * l + (e.val - 4 * (k + l))
      else
        4 * (l + k) + (e.val - (4 * (k + l) + 4 * k)) := by
  unfold swapEdge
  by_cases h0 : e.val < 8
  · simp only [h0, ↓reduceDIte, ↓reduceIte]
  · by_cases h1 : e.val < 4 * (k + l)
    · simp only [h0, h1, ↓reduceDIte, ↓reduceIte]
    · by_cases h2 : e.val < 4 * (k + l) + 4 * k
      · simp only [h0, h1, h2, ↓reduceDIte, ↓reduceIte]
      · simp only [h0, h1, h2, ↓reduceDIte, ↓reduceIte]

private theorem swapEdge_invol (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (e : Fin (2 * (4 * (k + l)))) :
    swapEdge l k hl hk (swapEdge k l hk hl e) = e := by
  have he := e.isLt
  apply Fin.ext
  rw [swapEdge_val]
  by_cases h8 : e.val < 8
  · have hv : (swapEdge k l hk hl e).val = e.val := by
      rw [swapEdge_val]; simp only [h8, ↓reduceIte]
    simp only [hv, h8, ↓reduceIte]
  · by_cases hloc : e.val < 4 * (k + l)
    · have hf2 : 2 ≤ e.val / 4 := by omega
      have hs2 := swapFibre_ge_two k l hk hl ⟨e.val / 4, by omega⟩ hf2
      have hslt := (swapFibre k l hk hl ⟨e.val / 4, by omega⟩).isLt
      have hv : (swapEdge k l hk hl e).val =
          4 * (swapFibre k l hk hl ⟨e.val / 4, by omega⟩).val + e.val % 4 := by
        rw [swapEdge_val]; simp only [h8, hloc, ↓reduceIte, ↓reduceDIte]
      have hnot8 : ¬ (swapEdge k l hk hl e).val < 8 := by omega
      have hltloc : (swapEdge k l hk hl e).val < 4 * (l + k) := by omega
      simp only [hnot8, hltloc, ↓reduceIte, ↓reduceDIte]
      have hdiv : (swapEdge k l hk hl e).val / 4 =
          (swapFibre k l hk hl ⟨e.val / 4, by omega⟩).val := by omega
      have hmod : (swapEdge k l hk hl e).val % 4 = e.val % 4 := by omega
      have hfeq : (⟨(swapEdge k l hk hl e).val / 4, by omega⟩ : Fin (l + k)) =
          swapFibre k l hk hl ⟨e.val / 4, by omega⟩ := Fin.ext hdiv
      rw [hfeq, swapFibre_invol, hmod]
      dsimp only
      omega
    · by_cases ha1 : e.val < 4 * (k + l) + 4 * k
      · have hv : (swapEdge k l hk hl e).val = 4 * (l + k) + 4 * l + (e.val - 4 * (k + l)) := by
          rw [swapEdge_val]; simp only [h8, hloc, ha1, ↓reduceIte, ↓reduceDIte]
        simp only [hv, show ¬ (4 * (l + k) + 4 * l + (e.val - 4 * (k + l)) < 8) by omega,
                   show ¬ (4 * (l + k) + 4 * l + (e.val - 4 * (k + l)) < 4 * (l + k)) by omega,
                   show ¬ (4 * (l + k) + 4 * l + (e.val - 4 * (k + l)) < 4 * (l + k) + 4 * l) by omega,
                   ↓reduceIte, ↓reduceDIte]
        omega
      · have hv : (swapEdge k l hk hl e).val = 4 * (l + k) + (e.val - (4 * (k + l) + 4 * k)) := by
          rw [swapEdge_val]; simp only [h8, hloc, ha1, ↓reduceIte, ↓reduceDIte]
        simp only [hv, show ¬ (4 * (l + k) + (e.val - (4 * (k + l) + 4 * k)) < 8) by omega,
                   show ¬ (4 * (l + k) + (e.val - (4 * (k + l) + 4 * k)) < 4 * (l + k)) by omega,
                   show (4 * (l + k) + (e.val - (4 * (k + l) + 4 * k)) < 4 * (l + k) + 4 * l) by omega,
                   ↓reduceIte, ↓reduceDIte]
        omega

private theorem swapEdge_bij (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    IsBijective (swapEdge k l hk hl) := by
  constructor
  · intro u v huv
    have h := congrArg (swapEdge l k hl hk) huv
    rw [swapEdge_invol, swapEdge_invol] at h
    exact h
  · intro y
    exact ⟨swapEdge l k hl hk y, swapEdge_invol l k hl hk y⟩

theorem fgraph_arc_swap {k l p q : Nat}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (h : HasEdgeIdTwoDecomp (FGraphAlg k l p q hk hl hkl hp hq)) :
    HasEdgeIdTwoDecomp (FGraphAlg l k q p hl hk (by omega) hq hp) := by
  refine HasEdgeIdTwoDecomp.transport
    (swapVert k l hk hl) (swapVert_bij k l hk hl)
    (swapEdge k l hk hl) (swapEdge_bij k l hk hl) ?_ h
  intro e
  apply undirOfEq
  show (swapVert k l hk hl (tbAlgEnds k l ⟨p, hp⟩ ⟨q, hq⟩ hk hl hkl e).val.1,
        swapVert k l hk hl (tbAlgEnds k l ⟨p, hp⟩ ⟨q, hq⟩ hk hl hkl e).val.2) =
       (tbAlgEnds l k ⟨q, hq⟩ ⟨p, hp⟩ hl hk (by omega) (swapEdge k l hk hl e)).val
  have he := e.isLt
  by_cases h4 : e.val < 4
  · have h8 : e.val < 8 := by omega
    have hv : (swapEdge k l hk hl e).val = e.val := by rw [swapEdge_val]; simp only [h8, ↓reduceIte]
    unfold tbAlgEnds; dsimp only
    simp only [h4, hv, ↓reduceIte, tbCross, swapVert_pack]
    apply Prod.ext <;> (apply Fin.ext; simp only [tbPack, swapFibre_val, show (0 : Nat) < 2 by decide, show (1 : Nat) < 2 by decide, ↓reduceIte])
  · by_cases h6 : e.val < 6
    · have h8 : e.val < 8 := by omega
      have hv : (swapEdge k l hk hl e).val = e.val := by rw [swapEdge_val]; simp only [h8, ↓reduceIte]
      unfold tbAlgEnds; dsimp only
      simp only [h4, h6, hv, ↓reduceIte, tbLocal, swapVert_pack]
      apply Prod.ext <;> (apply Fin.ext; simp only [tbPack, swapFibre_val, show (0 : Nat) < 2 by decide, ↓reduceIte])
    · by_cases h8 : e.val < 8
      · have hv : (swapEdge k l hk hl e).val = e.val := by rw [swapEdge_val]; simp only [h8, ↓reduceIte]
        unfold tbAlgEnds; dsimp only
        simp only [h4, h6, h8, hv, ↓reduceIte, tbLocal, swapVert_pack]
        apply Prod.ext <;> (apply Fin.ext; simp only [tbPack, swapFibre_val, show (1 : Nat) < 2 by decide, ↓reduceIte])
      · by_cases hloc : e.val < 4 * (k + l)
        · have hf2 : 2 ≤ e.val / 4 := by omega
          have hs2 := swapFibre_ge_two k l hk hl ⟨e.val / 4, by omega⟩ hf2
          have hslt := (swapFibre k l hk hl ⟨e.val / 4, by omega⟩).isLt
          have hv : (swapEdge k l hk hl e).val =
              4 * (swapFibre k l hk hl ⟨e.val / 4, by omega⟩).val + e.val % 4 := by
            rw [swapEdge_val]; simp only [h8, hloc, ↓reduceIte, ↓reduceDIte]
          unfold tbAlgEnds; dsimp only
          simp only [h4, h6, h8, hloc,
                     show ¬ (swapEdge k l hk hl e).val < 4 by omega,
                     show ¬ (swapEdge k l hk hl e).val < 6 by omega,
                     show ¬ (swapEdge k l hk hl e).val < 8 by omega,
                     show (swapEdge k l hk hl e).val < 4 * (l + k) by omega,
                     ↓reduceIte, ↓reduceDIte, tbLocal, swapVert_pack]
          have hlow : tbLow (swapEdge k l hk hl e).val = tbLow e.val := by
            apply Fin.ext; change (swapEdge k l hk hl e).val % 4 = e.val % 4; omega
          have hdiv : (⟨(swapEdge k l hk hl e).val / 4, by omega⟩ : Fin (l + k)) =
              swapFibre k l hk hl ⟨e.val / 4, by omega⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [hlow, hdiv]
        · by_cases harc1 : e.val < 4 * (k + l) + 4 * k
          · have hv : (swapEdge k l hk hl e).val = 4 * (l + k) + 4 * l + (e.val - 4 * (k + l)) := by
              rw [swapEdge_val]; simp only [h8, hloc, harc1, ↓reduceIte, ↓reduceDIte]
            unfold tbAlgEnds; dsimp only
            simp only [h4, h6, h8, hloc, harc1,
                       show ¬ (swapEdge k l hk hl e).val < 4 by omega,
                       show ¬ (swapEdge k l hk hl e).val < 6 by omega,
                       show ¬ (swapEdge k l hk hl e).val < 8 by omega,
                       show ¬ (swapEdge k l hk hl e).val < 4 * (l + k) by omega,
                       show ¬ (swapEdge k l hk hl e).val < 4 * (l + k) + 4 * l by omega,
                       ↓reduceIte, ↓reduceDIte, tbArc, tbCross, swapVert_pack]
            have hlow : tbLow (swapEdge k l hk hl e).val = tbLow e.val := by
              apply Fin.ext; change (swapEdge k l hk hl e).val % 4 = e.val % 4; omega
            have hstep : ((swapEdge k l hk hl e).val - (4 * (l + k) + 4 * l)) / 4 =
                (e.val - 4 * (k + l)) / 4 := by omega
            have hslt : (e.val - 4 * (k + l)) / 4 < k := by omega
            apply Prod.ext
            · apply Fin.ext; simp only [tbPack, swapFibre_val, hlow, hstep]
              split <;> (try split) <;> (try split) <;> omega
            · apply Fin.ext; simp only [tbPack, swapFibre_val, hlow, hstep]
              split <;> (try split) <;> (try split) <;> omega
          · have hv : (swapEdge k l hk hl e).val = 4 * (l + k) + (e.val - (4 * (k + l) + 4 * k)) := by
              rw [swapEdge_val]; simp only [h8, hloc, harc1, ↓reduceIte, ↓reduceDIte]
            unfold tbAlgEnds; dsimp only
            simp only [h4, h6, h8, hloc, harc1,
                       show ¬ (swapEdge k l hk hl e).val < 4 by omega,
                       show ¬ (swapEdge k l hk hl e).val < 6 by omega,
                       show ¬ (swapEdge k l hk hl e).val < 8 by omega,
                       show ¬ (swapEdge k l hk hl e).val < 4 * (l + k) by omega,
                       show (swapEdge k l hk hl e).val < 4 * (l + k) + 4 * l by omega,
                       ↓reduceIte, ↓reduceDIte, tbArc, tbCross, swapVert_pack]
            have hlow : tbLow (swapEdge k l hk hl e).val = tbLow e.val := by
              apply Fin.ext; change (swapEdge k l hk hl e).val % 4 = e.val % 4; omega
            have hstep : ((swapEdge k l hk hl e).val - 4 * (l + k)) / 4 =
                (e.val - (4 * (k + l) + 4 * k)) / 4 := by omega
            have hslt : (e.val - (4 * (k + l) + 4 * k)) / 4 < l := by omega
            apply Prod.ext
            · apply Fin.ext; simp only [tbPack, swapFibre_val, hlow, hstep]
              split <;> (try split) <;> (try split) <;> omega
            · apply Fin.ext; simp only [tbPack, swapFibre_val, hlow, hstep]
              split <;> (try split) <;> (try split) <;> omega

/-! ### Part 2: Elementary `countList` and Local Route Helpers -/

def countList {α : Type} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | x :: xs => (if x = a then 1 else 0) + countList a xs

theorem countList_append {α : Type} [DecidableEq α] (a : α) (xs ys : List α) :
    countList a (xs ++ ys) = countList a xs + countList a ys := by
  induction xs with
  | nil => simp [countList]
  | cons x xs ih => simp [countList, ih, Nat.add_assoc]

theorem countList_reverse {α : Type} [DecidableEq α] (a : α) (xs : List α) :
    countList a xs.reverse = countList a xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, countList_append, ih]
    simp [countList, Nat.add_comm]

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_append (xs ys : List Nat) :
    sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih, Nat.add_assoc]

theorem countList_flatMap {α β : Type} [DecidableEq β]
    (b : β) (f : α → List β) (xs : List α) :
    countList b (xs.flatMap f) = sumList (xs.map (fun x => countList b (f x))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_cons, countList_append, sumList, ih]

theorem countList_map_disjoint {α β : Type} [DecidableEq β]
    (f : α → β) (b : β) (xs : List α) (hdisj : ∀ x, f x ≠ b) :
    countList b (xs.map f) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [countList, hdisj x, ih]

theorem countList_pos_iff_mem {α : Type} [DecidableEq α] (a : α) (xs : List α) :
    0 < countList a xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [countList]
  | cons x xs ih =>
    simp only [countList, List.mem_cons]
    by_cases hx : x = a
    · subst hx
      simp only [↓reduceIte, true_or, iff_true]
      omega
    · simp only [hx, ↓reduceIte, Nat.zero_add]
      exact ih.trans ⟨Or.inr, fun h => h.resolve_left (Ne.symm hx)⟩

theorem countList_getElem_ge_one {α : Type} [DecidableEq α] (xs : List α)
    (i : Nat) (hi : i < xs.length) : 1 ≤ countList xs[i] xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [countList]
    | succ j =>
      have hj : j < xs.length := Nat.lt_of_succ_lt_succ hi
      have h := ih j hj
      simp only [List.getElem_cons_succ, countList]
      omega

theorem list_getElem_inj_of_count_le_one {α : Type} [DecidableEq α] (xs : List α)
    (hcount : ∀ a, countList a xs ≤ 1) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (heq : xs[i] = xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    have hcount' : ∀ a, countList a xs ≤ 1 := by
      intro a
      have h := hcount a
      simp only [countList] at h
      omega
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        have h1 := countList_getElem_ge_one xs j' hj'
        have hx : xs[j'] = x := heq.symm
        rw [hx] at h1
        have htot := hcount x
        simp only [countList, ↓reduceIte] at htot
        omega
    | succ i' =>
      cases j with
      | zero =>
        have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
        have h1 := countList_getElem_ge_one xs i' hi'
        have hx : xs[i'] = x := heq
        rw [hx] at h1
        have htot := hcount x
        simp only [countList, ↓reduceIte] at htot
        omega
      | succ j' =>
        have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        exact congrArg Nat.succ (ih hcount' hi' hj' heq)

theorem list_mem_iff_exists_getElem {α : Type} (a : α) (xs : List α) :
    a ∈ xs ↔ ∃ (i : Nat) (hi : i < xs.length), xs[i] = a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl | hmem
      · exact ⟨0, by simp, rfl⟩
      · rcases ih.mp hmem with ⟨i, hi, rfl⟩
        exact ⟨i + 1, by simp [hi], rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => simp
      | succ j => exact List.mem_cons_of_mem _ (ih.mpr ⟨j, Nat.lt_of_succ_lt_succ hi, rfl⟩)

theorem countList_eq_list_count {α : Type} [DecidableEq α] (a : α) (xs : List α) :
    countList a xs = xs.count a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [countList, List.count_cons, ih, beq_iff_eq]
    by_cases h : x = a <;> simp [h, Nat.add_comm]

theorem countList_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (a : α) (xs : List α) :
    countList (f a) (xs.map f) = countList a xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, countList, ih]
    by_cases h : x = a
    · subst h; simp
    · have hne : f x ≠ f a := fun heq => h (hf heq)
      simp [h, hne]

theorem countList_finRange {n : Nat} (i₀ : Fin n) :
    countList i₀ (List.finRange n) = 1 := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ m ih =>
    rw [List.finRange_succ]
    simp only [countList]
    cases i₀ using Fin.cases with
    | zero =>
      have h0 : countList (0 : Fin (m + 1)) ((List.finRange m).map Fin.succ) = 0 :=
        countList_map_disjoint Fin.succ 0 (List.finRange m) (fun x => Fin.succ_ne_zero x)
      simp [h0]
    | succ j =>
      have hne : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      have hmap : countList j.succ ((List.finRange m).map Fin.succ) = countList j (List.finRange m) :=
        countList_map_inj Fin.succ (fun _ _ h => Fin.succ_inj.mp h) j (List.finRange m)
      simp [hne, hmap, ih j]

theorem sumList_map_ite_unique {n : Nat} (p : Fin n → Prop) [DecidablePred p]
    (i₀ : Fin n) (hp : p i₀) (huniq : ∀ i, p i → i = i₀) :
    sumList ((List.finRange n).map (fun i => if p i then 1 else 0)) = 1 := by
  have haux : ∀ (xs : List (Fin n)),
      sumList (xs.map (fun i => if p i then 1 else 0)) = countList i₀ xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, sumList, countList, ih]
      by_cases hpx : p x
      · have hx : x = i₀ := huniq x hpx
        simp only [hpx, ↓reduceIte]
        rw [hx]; simp only [↓reduceIte]
      · have hx : x ≠ i₀ := fun h => hpx (h ▸ hp)
        simp only [hpx, hx, ↓reduceIte]
  rw [haux]
  exact countList_finRange i₀

theorem sumList_map_zero {α : Type} (xs : List α) :
    sumList (xs.map (fun _ => 0)) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [sumList, ih]

theorem sumList_map_add {α : Type} (f g : α → Nat) (xs : List α) :
    sumList (xs.map (fun x => f x + g x)) = sumList (xs.map f) + sumList (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumList, ih]; omega

theorem sumList_count_eq_length {N : Nat} (xs : List (Fin N))
    (h1 : ∀ a : Fin N, countList a xs = 1) : xs.length = N := by
  have haux : ∀ (l : List (Fin N)), sumList ((List.finRange N).map (fun a => countList a l)) = l.length := by
    intro l
    induction l with
    | nil =>
      simp only [countList]
      exact sumList_map_zero (List.finRange N)
    | cons x xs ih =>
      simp only [countList, List.length_cons]
      rw [sumList_map_add (fun a => if x = a then 1 else 0) (fun a => countList a xs), ih]
      have h1x : sumList ((List.finRange N).map (fun a => if x = a then 1 else 0)) = 1 :=
        sumList_map_ite_unique (fun a => x = a) x rfl (fun a h => h.symm)
      omega
  have hsum : sumList ((List.finRange N).map (fun a => countList a xs)) = N := by
    have hmap : (List.finRange N).map (fun a => countList a xs) = (List.finRange N).map (fun _ => 1) := by
      congr 1; funext a; exact h1 a
    rw [hmap]
    have hones : ∀ (ls : List (Fin N)), sumList (ls.map (fun _ => 1)) = ls.length := by
      intro ls
      induction ls with
      | nil => rfl
      | cons _ ts iht => simp [sumList, iht]; omega
    rw [hones, List.length_finRange]
  rw [← haux xs, hsum]

def normPair (u v : Nat) : Nat × Nat :=
  if u ≤ v then (u, v) else (v, u)

theorem normPair_comm (u v : Nat) : normPair u v = normPair v u := by
  unfold normPair
  split <;> split <;> first | rfl | (apply Prod.ext <;> omega)

def normPairToFin12 (u v : Nat) : Fin 12 :=
  let pr := normPair u v
  if pr = (0, 1) then ⟨0, by decide⟩
  else if pr = (2, 3) then ⟨1, by decide⟩
  else if pr = (0, 2) then ⟨2, by decide⟩
  else if pr = (1, 3) then ⟨3, by decide⟩
  else if pr = (4, 5) then ⟨4, by decide⟩
  else if pr = (6, 7) then ⟨5, by decide⟩
  else if pr = (4, 6) then ⟨6, by decide⟩
  else if pr = (5, 7) then ⟨7, by decide⟩
  else if pr = (0, 4) then ⟨8, by decide⟩
  else if pr = (1, 5) then ⟨9, by decide⟩
  else if pr = (2, 6) then ⟨10, by decide⟩
  else ⟨11, by decide⟩

def routePairs (ys : List Nat) : List (Nat × Nat) :=
  ys.zip (ys.drop 1)

def routeOk (m : Fin 16) (x : Fin 4) : Bool :=
  let ys := twoLayerRoute m x.val
  decide (2 ≤ ys.length) &&
  decide (ys.head? = some x.val) &&
  decide (ys.getLast? = some (4 + x.val)) &&
  ys.all (fun v => decide (v < 8)) &&
  (routePairs ys).all (fun uv =>
    let e := normPairToFin12 uv.1 uv.2
    decide (normPair uv.1 uv.2 = tbRequiredEdge e))

theorem routeOk_all :
    ∀ (m : Fin 16), 0 < m.val → m.val < 15 → ∀ (x : Fin 4), routeOk m x = true := by
  decide

theorem normPairToFin12_tbRequired :
    ∀ e : Fin 12, normPairToFin12 (tbRequiredEdge e).1 (tbRequiredEdge e).2 = e := by
  decide

private theorem routePairs_append_two (xs : List Nat) (b a : Nat) :
    routePairs (xs ++ [b, a]) = routePairs (xs ++ [b]) ++ [(b, a)] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      show (x, y) :: routePairs ((y :: ys) ++ [b, a]) =
           (x, y) :: (routePairs ((y :: ys) ++ [b]) ++ [(b, a)])
      rw [ih]

theorem routePairs_reverse (ys : List Nat) :
    routePairs ys.reverse = (routePairs ys).reverse.map (fun uv => (uv.2, uv.1)) := by
  induction ys with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      have h1 : routePairs (a :: b :: r) = (a, b) :: routePairs (b :: r) := rfl
      rw [h1, List.reverse_cons (a := (a, b)), List.map_append, List.map_singleton, ← ih]
      rw [List.reverse_cons (a := a), List.reverse_cons (a := b), List.append_assoc]
      exact routePairs_append_two r.reverse b a

end AlspachSixReg
