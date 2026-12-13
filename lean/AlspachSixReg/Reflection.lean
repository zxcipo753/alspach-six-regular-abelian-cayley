import AlspachSixReg.SpecGate

namespace AlspachSixReg

/-- Kernel-friendly universal check over `0 ≤ i < n`. -/
def allLt (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && allLt k p

theorem allLt_iff (n : Nat) (p : Nat → Bool) :
    allLt n p = true ↔ ∀ i : Nat, i < n → p i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi; exact False.elim (Nat.not_lt_zero i hi)
    · intro _; rfl
  | succ k ih =>
    simp only [allLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hlt⟩ i hi
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl h => exact hlt i h
      | inr h => rw [h]; exact hk
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k))⟩

/-- Safe `Nat` lookup in a `List Nat`, returning `0` out of bounds. -/
def getNat (xs : List Nat) (i : Nat) : Nat :=
  xs.getD i 0

/-- Safe pair lookup in a `List (Nat × Nat)`, returning `(0, 0)` out of bounds. -/
def getPair (xs : List (Nat × Nat)) (i : Nat) : Nat × Nat :=
  xs.getD i (0, 0)

/-- Construct a bijection `Fin n → Fin n` from two `List Nat` tables `f, g` verified by `allLt`. -/
def checkBij (n : Nat) (f g : List Nat) : Bool :=
  allLt n fun i =>
    let y := getNat f i
    let x := getNat g i
    decide (y < n) && decide (x < n) &&
    decide (getNat g y = i) && decide (getNat f x = i)

theorem checkBij_sound {n : Nat} {f g : List Nat} (h : checkBij n f g = true) :
    (∀ i : Nat, i < n → getNat f i < n) ∧
    (∀ i : Nat, i < n → getNat g i < n) ∧
    (∀ i : Nat, i < n → getNat g (getNat f i) = i) ∧
    (∀ i : Nat, i < n → getNat f (getNat g i) = i) := by
  have hall := (allLt_iff n _).mp h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := hall i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1.1
  · intro i hi
    have h1 := hall i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1.2
  · intro i hi
    have h1 := hall i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.2
  · intro i hi
    have h1 := hall i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.2

def finFunOfList (n : Nat) (f : List Nat) (h : ∀ i, i < n → getNat f i < n) : Fin n → Fin n :=
  fun i => ⟨getNat f i.val, h i.val i.isLt⟩

theorem finFunOfList_bijective {n : Nat} {f g : List Nat} (h : checkBij n f g = true) :
    IsBijective (finFunOfList n f (checkBij_sound h).1) := by
  rcases checkBij_sound h with ⟨hf, hg, hgf, hfg⟩
  constructor
  · intro i j hij
    have hv := congrArg Fin.val hij
    dsimp only [finFunOfList] at hv
    have hi := hgf i.val i.isLt
    have hj := hgf j.val j.isLt
    rw [hv] at hi
    exact Fin.ext (hi.symm.trans hj)
  · intro y
    refine ⟨⟨getNat g y.val, hg y.val y.isLt⟩, ?_⟩
    exact Fin.ext (hfg y.val y.isLt)

/-- Boolean undirected edge match on `Nat` vertices. -/
def sameUndirBool (u v a b : Nat) : Bool :=
  (decide (u = a) && decide (v = b)) || (decide (u = b) && decide (v = a))

theorem sameUndirBool_sound {n : Nat} {u v a b : Fin n}
    (h : sameUndirBool u.val v.val a.val b.val = true) :
    SameUndirEdge u v a b := by
  simp only [sameUndirBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
  · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩

/-- Certificate for an edge-ID 2-decomposition of a quartic multigraph on `n` vertices (`2 * n` edges). -/
structure QuarticCert where
  v0 : List Nat
  v0Inv : List Nat
  e0 : List Nat
  v1 : List Nat
  v1Inv : List Nat
  e1 : List Nat
  owner : List (Nat × Nat)

/-- O(n) kernel-reducible checker for `QuarticCert` against an explicit `EdgeIdGraph n (2 * n)`. -/
def checkEdgeId2 {n : Nat} (G : EdgeIdGraph n (2 * n)) (cert : QuarticCert) : Bool :=
  decide (3 ≤ n) &&
  checkBij n cert.v0 cert.v0Inv &&
  checkBij n cert.v1 cert.v1Inv &&
  (allLt n fun i =>
    let e := getNat cert.e0 i
    let u := getNat cert.v0 i
    let w := getNat cert.v0 ((i + 1) % n)
    if h : e < 2 * n then
      let ends := G.ends ⟨e, h⟩
      decide (getPair cert.owner e = (0, i)) && sameUndirBool u w ends.1.val ends.2.val
    else false) &&
  (allLt n fun i =>
    let e := getNat cert.e1 i
    let u := getNat cert.v1 i
    let w := getNat cert.v1 ((i + 1) % n)
    if h : e < 2 * n then
      let ends := G.ends ⟨e, h⟩
      decide (getPair cert.owner e = (1, i)) && sameUndirBool u w ends.1.val ends.2.val
    else false) &&
  (allLt (2 * n) fun e =>
    let p := getPair cert.owner e
    decide (p.2 < n) &&
    ((decide (p.1 = 0) && decide (getNat cert.e0 p.2 = e)) ||
     (decide (p.1 = 1) && decide (getNat cert.e1 p.2 = e))))

theorem checkEdgeId2_sound {n : Nat} (G : EdgeIdGraph n (2 * n)) (cert : QuarticCert)
    (h : checkEdgeId2 G cert = true) :
    HasEdgeIdTwoDecomp G := by
  simp only [checkEdgeId2, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hn3, hbij0⟩, hbij1⟩, hc0⟩, hc1⟩, hcov⟩
  have h0_all := (allLt_iff n _).mp hc0
  have h1_all := (allLt_iff n _).mp hc1
  have hcov_all := (allLt_iff (2 * n) _).mp hcov
  have he0_lt : ∀ i : Nat, i < n → getNat cert.e0 i < 2 * n := by
    intro i hi
    have hi' := h0_all i hi
    split at hi'
    · assumption
    · exact False.elim (Bool.noConfusion hi')
  have he1_lt : ∀ i : Nat, i < n → getNat cert.e1 i < 2 * n := by
    intro i hi
    have hi' := h1_all i hi
    split at hi'
    · assumption
    · exact False.elim (Bool.noConfusion hi')
  have h0_own : ∀ i : Nat, i < n → getPair cert.owner (getNat cert.e0 i) = (0, i) := by
    intro i hi
    have hi' := h0_all i hi
    split at hi'
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi'; exact hi'.1
    · exact False.elim (Bool.noConfusion hi')
  have h1_own : ∀ i : Nat, i < n → getPair cert.owner (getNat cert.e1 i) = (1, i) := by
    intro i hi
    have hi' := h1_all i hi
    split at hi'
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi'; exact hi'.1
    · exact False.elim (Bool.noConfusion hi')
  let v0f := finFunOfList n cert.v0 (checkBij_sound hbij0).1
  let v1f := finFunOfList n cert.v1 (checkBij_sound hbij1).1
  let e0f : Fin n → Fin (2 * n) := fun i => ⟨getNat cert.e0 i.val, he0_lt i.val i.isLt⟩
  let e1f : Fin n → Fin (2 * n) := fun i => ⟨getNat cert.e1 i.val, he1_lt i.val i.isLt⟩
  refine ⟨
    { n_ge_three := hn3
      verts := fun c => if c.val = 0 then v0f else v1f
      edges := fun c => if c.val = 0 then e0f else e1f
      is_ham := fun c => by
        cases c with
        | mk cv hcv =>
          cases cv with
          | zero =>
            dsimp only
            refine
              { n_ge_three := hn3
                verts_bij := finFunOfList_bijective hbij0
                edges_inj := fun i j hij => by
                  have hv : getNat cert.e0 i.val = getNat cert.e0 j.val := congrArg Fin.val hij
                  have h1 := h0_own i.val i.isLt
                  have h2 := h0_own j.val j.isLt
                  rw [hv] at h1
                  have hpair := h1.symm.trans h2
                  exact Fin.ext (Prod.mk.inj hpair).2
                step_ends := fun i => by
                  have hi' := h0_all i.val i.isLt
                  split at hi'
                  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi'
                    exact sameUndirBool_sound hi'.2
                  · exact False.elim (Bool.noConfusion hi') }
          | succ cv' =>
            have hne : cv' + 1 ≠ 0 := Nat.succ_ne_zero cv'
            simp only [hne, ↓reduceIte]
            refine
              { n_ge_three := hn3
                verts_bij := finFunOfList_bijective hbij1
                edges_inj := fun i j hij => by
                  have hv : getNat cert.e1 i.val = getNat cert.e1 j.val := congrArg Fin.val hij
                  have h1 := h1_own i.val i.isLt
                  have h2 := h1_own j.val j.isLt
                  rw [hv] at h1
                  have hpair := h1.symm.trans h2
                  exact Fin.ext (Prod.mk.inj hpair).2
                step_ends := fun i => by
                  have hi' := h1_all i.val i.isLt
                  split at hi'
                  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi'
                    exact sameUndirBool_sound hi'.2
                  · exact False.elim (Bool.noConfusion hi') }
      edge_disjoint := fun i j heq => by
        dsimp only at heq
        have hv : getNat cert.e0 i.val = getNat cert.e1 j.val := congrArg Fin.val heq
        have h1 := h0_own i.val i.isLt
        have h2 := h1_own j.val j.isLt
        rw [hv] at h1
        have hpair := h1.symm.trans h2
        exact Nat.noConfusion (Prod.mk.inj hpair).1
      edge_cover := fun e => by
        have he := hcov_all e.val e.isLt
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at he
        rcases he with ⟨hlt, ⟨hc0', he0'⟩ | ⟨hc1', he1'⟩⟩
        · exact ⟨⟨0, by decide⟩, ⟨(getPair cert.owner e.val).2, hlt⟩, Fin.ext he0'⟩
        · exact ⟨⟨1, by decide⟩, ⟨(getPair cert.owner e.val).2, hlt⟩, Fin.ext he1'⟩ }⟩

/-- Certificate for an edge-ID 3-decomposition of a 6-regular graph on `n` vertices (`3 * n` edges). -/
structure SexticCert where
  v0 : List Nat
  v0Inv : List Nat
  e0 : List Nat
  v1 : List Nat
  v1Inv : List Nat
  e1 : List Nat
  v2 : List Nat
  v2Inv : List Nat
  e2 : List Nat
  owner : List (Nat × Nat)

/-- O(n) kernel-reducible checker for `SexticCert` against an explicit `EdgeIdGraph n (3 * n)`. -/
def checkEdgeId3 {n : Nat} (G : EdgeIdGraph n (3 * n)) (cert : SexticCert) : Bool :=
  decide (3 ≤ n) &&
  checkBij n cert.v0 cert.v0Inv &&
  checkBij n cert.v1 cert.v1Inv &&
  checkBij n cert.v2 cert.v2Inv &&
  (allLt n fun i =>
    let e := getNat cert.e0 i
    let u := getNat cert.v0 i
    let w := getNat cert.v0 ((i + 1) % n)
    if h : e < 3 * n then
      let ends := G.ends ⟨e, h⟩
      decide (getPair cert.owner e = (0, i)) && sameUndirBool u w ends.1.val ends.2.val
    else false) &&
  (allLt n fun i =>
    let e := getNat cert.e1 i
    let u := getNat cert.v1 i
    let w := getNat cert.v1 ((i + 1) % n)
    if h : e < 3 * n then
      let ends := G.ends ⟨e, h⟩
      decide (getPair cert.owner e = (1, i)) && sameUndirBool u w ends.1.val ends.2.val
    else false) &&
  (allLt n fun i =>
    let e := getNat cert.e2 i
    let u := getNat cert.v2 i
    let w := getNat cert.v2 ((i + 1) % n)
    if h : e < 3 * n then
      let ends := G.ends ⟨e, h⟩
      decide (getPair cert.owner e = (2, i)) && sameUndirBool u w ends.1.val ends.2.val
    else false) &&
  (allLt (3 * n) fun e =>
    let p := getPair cert.owner e
    decide (p.2 < n) &&
    ((decide (p.1 = 0) && decide (getNat cert.e0 p.2 = e)) ||
     (decide (p.1 = 1) && decide (getNat cert.e1 p.2 = e)) ||
     (decide (p.1 = 2) && decide (getNat cert.e2 p.2 = e))))

theorem checkEdgeId3_sound {n : Nat} (G : EdgeIdGraph n (3 * n)) (cert : SexticCert)
    (h : checkEdgeId3 G cert = true) :
    HasEdgeIdThreeDecomp G := by
  simp only [checkEdgeId3, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hn3, hbij0⟩, hbij1⟩, hbij2⟩, hc0⟩, hc1⟩, hc2⟩, hcov⟩
  have h0_all := (allLt_iff n _).mp hc0
  have h1_all := (allLt_iff n _).mp hc1
  have h2_all := (allLt_iff n _).mp hc2
  have hcov_all := (allLt_iff (3 * n) _).mp hcov
  have he0_lt : ∀ i, i < n → getNat cert.e0 i < 3 * n := fun i hi => by
    have hi' := h0_all i hi; split at hi'
    · assumption
    · exact False.elim (Bool.noConfusion hi')
  have he1_lt : ∀ i, i < n → getNat cert.e1 i < 3 * n := fun i hi => by
    have hi' := h1_all i hi; split at hi'
    · assumption
    · exact False.elim (Bool.noConfusion hi')
  have he2_lt : ∀ i, i < n → getNat cert.e2 i < 3 * n := fun i hi => by
    have hi' := h2_all i hi; split at hi'
    · assumption
    · exact False.elim (Bool.noConfusion hi')
  have h0_own : ∀ i, i < n → getPair cert.owner (getNat cert.e0 i) = (0, i) := fun i hi => by
    have hi' := h0_all i hi; split at hi'
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi'; exact hi'.1
    · exact False.elim (Bool.noConfusion hi')
  have h1_own : ∀ i, i < n → getPair cert.owner (getNat cert.e1 i) = (1, i) := fun i hi => by
    have hi' := h1_all i hi; split at hi'
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi'; exact hi'.1
    · exact False.elim (Bool.noConfusion hi')
  have h2_own : ∀ i, i < n → getPair cert.owner (getNat cert.e2 i) = (2, i) := fun i hi => by
    have hi' := h2_all i hi; split at hi'
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi'; exact hi'.1
    · exact False.elim (Bool.noConfusion hi')
  let v0f := finFunOfList n cert.v0 (checkBij_sound hbij0).1
  let v1f := finFunOfList n cert.v1 (checkBij_sound hbij1).1
  let v2f := finFunOfList n cert.v2 (checkBij_sound hbij2).1
  let e0f : Fin n → Fin (3 * n) := fun i => ⟨getNat cert.e0 i.val, he0_lt i.val i.isLt⟩
  let e1f : Fin n → Fin (3 * n) := fun i => ⟨getNat cert.e1 i.val, he1_lt i.val i.isLt⟩
  let e2f : Fin n → Fin (3 * n) := fun i => ⟨getNat cert.e2 i.val, he2_lt i.val i.isLt⟩
  let verts : Fin 3 → Fin n → Fin n := fun c =>
    match c.val with | 0 => v0f | 1 => v1f | _ => v2f
  let edges : Fin 3 → Fin n → Fin (3 * n) := fun c =>
    match c.val with | 0 => e0f | 1 => e1f | _ => e2f
  have hown_all : ∀ (c : Fin 3) (i : Fin n), getPair cert.owner (edges c i).val = (c.val, i.val) := by
    intro c i
    rcases c with ⟨cv, hcv⟩
    match cv, hcv with
    | 0, _ => exact h0_own i.val i.isLt
    | 1, _ => exact h1_own i.val i.isLt
    | 2, _ => exact h2_own i.val i.isLt
  refine ⟨
    { n_ge_three := hn3
      verts := verts
      edges := edges
      is_ham := fun c => by
        rcases c with ⟨cv, hcv⟩
        match cv, hcv with
        | 0, _ =>
          refine
            { n_ge_three := hn3
              verts_bij := finFunOfList_bijective hbij0
              edges_inj := fun i j hij => by
                have h1 := hown_all ⟨0, by decide⟩ i
                have h2 := hown_all ⟨0, by decide⟩ j
                rw [congrArg Fin.val hij] at h1
                exact Fin.ext (Prod.mk.inj (h1.symm.trans h2)).2
              step_ends := fun i => by
                have hi' := h0_all i.val i.isLt; split at hi'
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi'
                  exact sameUndirBool_sound hi'.2
                · exact False.elim (Bool.noConfusion hi') }
        | 1, _ =>
          refine
            { n_ge_three := hn3
              verts_bij := finFunOfList_bijective hbij1
              edges_inj := fun i j hij => by
                have h1 := hown_all ⟨1, by decide⟩ i
                have h2 := hown_all ⟨1, by decide⟩ j
                rw [congrArg Fin.val hij] at h1
                exact Fin.ext (Prod.mk.inj (h1.symm.trans h2)).2
              step_ends := fun i => by
                have hi' := h1_all i.val i.isLt; split at hi'
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi'
                  exact sameUndirBool_sound hi'.2
                · exact False.elim (Bool.noConfusion hi') }
        | 2, _ =>
          refine
            { n_ge_three := hn3
              verts_bij := finFunOfList_bijective hbij2
              edges_inj := fun i j hij => by
                have h1 := hown_all ⟨2, by decide⟩ i
                have h2 := hown_all ⟨2, by decide⟩ j
                rw [congrArg Fin.val hij] at h1
                exact Fin.ext (Prod.mk.inj (h1.symm.trans h2)).2
              step_ends := fun i => by
                have hi' := h2_all i.val i.isLt; split at hi'
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi'
                  exact sameUndirBool_sound hi'.2
                · exact False.elim (Bool.noConfusion hi') }
      edge_disjoint := fun c₁ c₂ hne i j heq => by
        have h1 := hown_all c₁ i
        have h2 := hown_all c₂ j
        rw [congrArg Fin.val heq] at h1
        exact hne (Fin.ext (Prod.mk.inj (h1.symm.trans h2)).1)
      edge_cover := fun e => by
        have he := hcov_all e.val e.isLt
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at he
        rcases he with ⟨hlt, (⟨hc0', he0'⟩ | ⟨hc1', he1'⟩) | ⟨hc2', he2'⟩⟩
        · exact ⟨⟨0, by decide⟩, ⟨(getPair cert.owner e.val).2, hlt⟩, by dsimp only [edges, e0f]; exact Fin.ext he0'⟩
        · exact ⟨⟨1, by decide⟩, ⟨(getPair cert.owner e.val).2, hlt⟩, by dsimp only [edges, e1f]; exact Fin.ext he1'⟩
        · exact ⟨⟨2, by decide⟩, ⟨(getPair cert.owner e.val).2, hlt⟩, by dsimp only [edges, e2f]; exact Fin.ext he2'⟩ }⟩

end AlspachSixReg
