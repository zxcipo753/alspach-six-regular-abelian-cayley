import AlspachSixReg.SpecGate
import AlspachSixReg.Reflection
import AlspachSixReg.BundleSeeds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace AlspachSixReg

/-
Core twisted square bundle definitions, algebraic graph and seed reduction,
mixed-cut existence, local two-layer route certificates, and arc-length induction.
-/

private theorem tbFinBound :
    ∀ {a b : Nat} (g : Fin a → Fin b), Function.Injective g → a ≤ b := by
  intro a
  induction a with
  | zero =>
    intro b _ _
    exact Nat.zero_le b
  | succ a ih =>
    intro b g hg
    cases b with
    | zero =>
      exact Fin.elim0 (g ⟨a, Nat.lt_succ_self a⟩)
    | succ b =>
      let up (i : Fin a) : Fin (a + 1) :=
        ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self a)⟩
      let top : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
      let pivot := (g top).val
      let key (i : Fin a) := (g (up i)).val
      have hkey (i : Fin a) : key i ≠ pivot := by
        intro he
        have he' : g (up i) = g top := Fin.ext he
        exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val (hg he'))
      let g' (i : Fin a) : Fin b :=
        ⟨if key i < pivot then key i else key i - 1, by
          have hi : key i < b + 1 := (g (up i)).isLt
          have hp : pivot < b + 1 := (g top).isLt
          have hn := hkey i
          split <;> omega⟩
      have hg' : Function.Injective g' := by
        intro i j hij
        have he : (if key i < pivot then key i else key i - 1) =
            (if key j < pivot then key j else key j - 1) :=
          congrArg Fin.val hij
        have hi := hkey i
        have hj := hkey j
        have hk : key i = key j := by
          split at he <;> (try split at he) <;> omega
        have he' := hg (show g (up i) = g (up j) from Fin.ext hk)
        have hv : (up i).val = (up j).val := congrArg Fin.val he'
        exact Fin.ext hv
      exact Nat.succ_le_succ (ih g' hg')

theorem tbFinSize {n m : Nat} (f : Fin n → Fin m) (hf : IsBijective f) :
    n = m := by
  apply Nat.le_antisymm
  · exact tbFinBound f (fun {_ _} h => hf.1 _ _ h)
  · let g (y : Fin m) : Fin n := Classical.choose (hf.2 y)
    have hg (y : Fin m) : f (g y) = y := Classical.choose_spec (hf.2 y)
    apply tbFinBound g
    intro x y h
    exact (hg x).symm.trans ((congrArg f h).trans (hg y))

private theorem tbUndirMap {n m : Nat} (f : Fin n → Fin m) {a b c d : Fin n}
    (h : SameUndirEdge a b c d) : SameUndirEdge (f a) (f b) (f c) (f d) := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨congrArg f h₁, congrArg f h₂⟩
  · exact Or.inr ⟨congrArg f h₁, congrArg f h₂⟩

private theorem tbUndirTrans {n : Nat} {a b c d e f : Fin n}
    (h₁ : SameUndirEdge a b c d) (h₂ : SameUndirEdge c d e f) :
    SameUndirEdge a b e f := by
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h₂
  · exact SameUndirEdge.symm_pair h₂

private theorem tbHamTransport {n m m' : Nat}
    {G : EdgeIdGraph n m} {G' : EdgeIdGraph n m'}
    (fv : Fin n → Fin n) (hv : IsBijective fv)
    (fe : Fin m → Fin m') (he : IsBijective fe)
    (hend : ∀ e, SameUndirEdge (fv (G.ends e).1) (fv (G.ends e).2)
      (G'.ends (fe e)).1 (G'.ends (fe e)).2)
    {v : Fin n → Fin n} {s : Fin n → Fin m} (h : IsEdgeIdHamiltonCycle G v s) :
    IsEdgeIdHamiltonCycle G' (fun t => fv (v t)) (fun t => fe (s t)) where
  n_ge_three := h.n_ge_three
  verts_bij := IsBijective.comp hv h.verts_bij
  edges_inj := by
    intro i j hij
    exact h.edges_inj (he.1 _ _ hij)
  step_ends := fun t => tbUndirTrans (tbUndirMap fv (h.step_ends t)) (hend (s t))

theorem HasEdgeIdTwoDecomp.transport {n n' : Nat}
    {G : EdgeIdGraph n (2 * n)} {G' : EdgeIdGraph n' (2 * n')}
    (fv : Fin n → Fin n') (hv : IsBijective fv)
    (fe : Fin (2 * n) → Fin (2 * n')) (he : IsBijective fe)
    (hend : ∀ e, SameUndirEdge (fv (G.ends e).1) (fv (G.ends e).2)
      (G'.ends (fe e)).1 (G'.ends (fe e)).2)
    (h : HasEdgeIdTwoDecomp G) : HasEdgeIdTwoDecomp G' := by
  have hn := tbFinSize fv hv
  subst n'
  rcases h with ⟨w⟩
  exact ⟨{
    n_ge_three := w.n_ge_three
    verts := fun c i => fv (w.verts c i)
    edges := fun c i => fe (w.edges c i)
    is_ham := fun c => tbHamTransport fv hv fe he hend (w.is_ham c)
    edge_disjoint := fun i j hij => w.edge_disjoint i j (he.1 _ _ hij)
    edge_cover := by
      intro e
      rcases he.2 e with ⟨x, rfl⟩
      rcases w.edge_cover x with ⟨c, t, ht⟩
      exact ⟨c, t, congrArg fe ht⟩ }⟩

theorem HasEdgeIdThreeDecomp.transport {n n' : Nat}
    {G : EdgeIdGraph n (3 * n)} {G' : EdgeIdGraph n' (3 * n')}
    (fv : Fin n → Fin n') (hv : IsBijective fv)
    (fe : Fin (3 * n) → Fin (3 * n')) (he : IsBijective fe)
    (hend : ∀ e, SameUndirEdge (fv (G.ends e).1) (fv (G.ends e).2)
      (G'.ends (fe e)).1 (G'.ends (fe e)).2)
    (h : HasEdgeIdThreeDecomp G) : HasEdgeIdThreeDecomp G' := by
  have hn := tbFinSize fv hv
  subst n'
  rcases h with ⟨w⟩
  exact ⟨{
    n_ge_three := w.n_ge_three
    verts := fun c i => fv (w.verts c i)
    edges := fun c i => fe (w.edges c i)
    is_ham := fun c => tbHamTransport fv hv fe he hend (w.is_ham c)
    edge_disjoint := fun c d hcd i j hij =>
      w.edge_disjoint c d hcd i j (he.1 _ _ hij)
    edge_cover := by
      intro e
      rcases he.2 e with ⟨x, rfl⟩
      rcases w.edge_cover x with ⟨c, t, ht⟩
      exact ⟨c, t, congrArg fe ht⟩ }⟩

abbrev TBEnds (n : Nat) := {p : Fin n × Fin n // p.1 ≠ p.2}

def tbLow (v : Nat) : Fin 4 :=
  ⟨v % 4, Nat.mod_lt _ (by decide)⟩

def tbPack {n : Nat} (f : Fin n) (x : Fin 4) : Fin (4 * n) :=
  ⟨4 * f.val + x.val, by
    have hf := f.isLt
    have hx := x.isLt
    omega⟩

theorem tbPackBase {n : Nat} {f g : Fin n} {x y : Fin 4}
    (he : tbPack f x = tbPack g y) : f = g := by
  have h : 4 * f.val + x.val = 4 * g.val + y.val := congrArg Fin.val he
  have hx := x.isLt
  have hy := y.isLt
  apply Fin.ext
  omega

theorem tbPackLabel {n : Nat} (f : Fin n) {x y : Fin 4}
    (he : tbPack f x = tbPack f y) : x = y := by
  have h : 4 * f.val + x.val = 4 * f.val + y.val := congrArg Fin.val he
  exact Fin.ext (Nat.add_left_cancel h)

def tbCross {n : Nat} (f g : Fin n) (hne : f ≠ g) (x y : Fin 4) :
    TBEnds (4 * n) :=
  ⟨(tbPack f x, tbPack g y), fun h => hne (tbPackBase h)⟩

def tbSquare (r : Fin 4) : Fin 4 × Fin 4 :=
  if r.val = 0 then (0, 1)
  else if r.val = 1 then (2, 3)
  else if r.val = 2 then (0, 2)
  else (1, 3)

theorem tbSquareNe : ∀ r : Fin 4, (tbSquare r).1 ≠ (tbSquare r).2 := by
  decide

def tbLocal {n : Nat} (f : Fin n) (r : Fin 4) : TBEnds (4 * n) :=
  ⟨(tbPack f (tbSquare r).1, tbPack f (tbSquare r).2),
    fun h => tbSquareNe r (tbPackLabel f h)⟩

theorem tbXorBound : ∀ x y : Fin 4, (x.val ^^^ y.val) < 4 := by
  decide

def tbXor (x y : Fin 4) : Fin 4 :=
  ⟨x.val ^^^ y.val, tbXorBound x y⟩

def tbArc (n s m t : Nat) (d x : Fin 4)
    (hn : 2 ≤ n) (hs : 2 ≤ s) (hb : s + (m - 1) ≤ n) (ht : t < m) :
    TBEnds (4 * n) :=
  let u := if t = 0 then 0 else s + (t - 1)
  let v := if t + 1 = m then 1 else s + t
  have hu : u < n := by
    dsimp only [u]
    split
    · exact Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
    · omega
  have hv : v < n := by
    dsimp only [v]
    split
    · exact hn
    · omega
  have hne : u ≠ v := by
    dsimp only [u, v]
    split <;> (try split) <;> omega
  tbCross (n := n) ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Fin.val h)) x
    (if t + 1 = m then tbXor x d else x)

def tbAlgEnds (k l : Nat) (p q : Fin 4)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l)
    (e : Fin (2 * (4 * (k + l)))) : TBEnds (4 * (k + l)) :=
  let t := e.val
  let x := tbLow t
  have hn : 2 ≤ k + l := Nat.le_trans (by decide : 2 ≤ 5) hkl
  let z : Fin (k + l) := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩
  let o : Fin (k + l) := ⟨1, hn⟩
  have ht : t < 2 * (4 * (k + l)) := e.isLt
  if t < 4 then
    tbCross z o (fun h => (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val h)) x x
  else if t < 6 then tbLocal z x
  else if t < 8 then tbLocal o x
  else if h : t < 4 * (k + l) then
    tbLocal (n := k + l) ⟨t / 4, by omega⟩ x
  else if h : t < 4 * (k + l) + 4 * k then
    tbArc (k + l) 2 k ((t - 4 * (k + l)) / 4) p x
      hn (by decide) (by omega) (by omega)
  else
    tbArc (k + l) (k + 1) l ((t - (4 * (k + l) + 4 * k)) / 4) q x
      hn (Nat.succ_le_succ hk) (by omega) (by omega)

def FGraphAlg (k l p q : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l)
    (hp : p < 4) (hq : q < 4) : EdgeIdGraph (4 * (k + l)) (2 * (4 * (k + l))) where
  ends := fun e => (tbAlgEnds k l ⟨p, hp⟩ ⟨q, hq⟩ hk hl hkl e).val
  no_loops := fun e => (tbAlgEnds k l ⟨p, hp⟩ ⟨q, hq⟩ hk hl hkl e).property

private abbrev TBValid (k l p q : Nat) : Prop :=
  allLt (2 * (4 * (k + l))) (fun e =>
    let pr := getPair (fGraphEdgeList k l p q) e
    decide (pr.1 < 4 * (k + l)) && decide (pr.2 < 4 * (k + l)) &&
      decide (pr.1 ≠ pr.2)) = true

private def tbShiftCheck (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l)
    (p q : Fin 4) : Bool :=
  if hv : TBValid k l p.val q.val then
    decide (∀ e, (mkFGraph k l p.val q.val hv).ends e =
      (FGraphAlg k l p.val q.val hk hl hkl p.isLt q.isLt).ends e)
  else false

private def tbSeedCheck (k l : Nat) : Bool :=
  if hk : 1 ≤ k then
    if hl : 1 ≤ l then
      if hkl : 5 ≤ k + l then
        decide (∀ p q : Fin 4, tbShiftCheck k l hk hl hkl p q = true)
      else false
    else false
  else false

private theorem tbSeedCheckTrue {k l : Nat} (hs : IsSeedPair k l) :
    tbSeedCheck k l = true := by
  unfold IsSeedPair at hs
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem IsSeedPair.bounds {k l : Nat} (hs : IsSeedPair k l) :
    1 ≤ k ∧ 1 ≤ l ∧ 5 ≤ k + l := by
  unfold IsSeedPair at hs
  omega

private theorem tbPairEq {n : Nat} {p q : Fin n × Fin n} (he : p = q) :
    SameUndirEdge p.1 p.2 q.1 q.2 := by
  subst q
  exact SameUndirEdge.refl _ _

private theorem tbIdBij (α : Type) : IsBijective (@id α) :=
  ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

theorem seed_to_alg {k l p q : Nat} (hs : IsSeedPair k l) (hp : p < 4) (hq : q < 4) :
    HasEdgeIdTwoDecomp (FGraphAlg k l p q
      (IsSeedPair.bounds hs).1 (IsSeedPair.bounds hs).2.1 (IsSeedPair.bounds hs).2.2 hp hq) := by
  obtain ⟨hk, hl, hkl⟩ := IsSeedPair.bounds hs
  have hc : decide (∀ x y : Fin 4, tbShiftCheck k l hk hl hkl x y = true) = true := by
    simpa only [tbSeedCheck, dite_eq_left hk, dite_eq_left hl, dite_eq_left hkl] using tbSeedCheckTrue hs
  have hz := (of_decide_eq_true hc) ⟨p, hp⟩ ⟨q, hq⟩
  by_cases hv : TBValid k l p q
  · have he : decide (∀ e, (mkFGraph k l p q hv).ends e =
        (FGraphAlg k l p q hk hl hkl hp hq).ends e) = true := by
      simpa only [tbShiftCheck, dite_eq_left hv] using hz
    refine HasEdgeIdTwoDecomp.transport (G := mkFGraph k l p q hv)
      id (tbIdBij _) id (tbIdBij _) ?_ (all_112_bundle_seeds hs hp hq hv)
    intro e
    exact tbPairEq ((of_decide_eq_true he) e)
  · have hbad : false = true := by
      simpa only [tbShiftCheck, dite_eq_right hv] using hz
    cases hbad

def arcOneId {k l : Nat} (a : Fin k) (x : Fin 4) : Fin (2 * (4 * (k + l))) :=
  ⟨4 * (k + l) + 4 * a.val + x.val, by
    have ha := a.isLt
    have hx := x.isLt
    omega⟩

def ArcOneHit {k l : Nat} (seq : Fin (4 * (k + l)) → Fin (2 * (4 * (k + l))))
    (a : Fin k) : Prop :=
  ∃ (i : Fin (4 * (k + l))) (x : Fin 4), seq i = arcOneId (l := l) a x

private def TBBand (a b f : Nat) : Prop := 2 + a ≤ f ∧ f < 2 + b

private def TBBandV {n : Nat} (a b : Nat) (v : Fin n) : Prop :=
  TBBand a b (v.val / 4)

private def TBStable {n : Nat} (a b : Nat) (e : TBEnds n) : Prop :=
  TBBandV a b e.val.1 ↔ TBBandV a b e.val.2

private theorem tbBandPack {n : Nat} (a b : Nat) (f : Fin n) (x : Fin 4) :
    TBBandV a b (tbPack f x) ↔ TBBand a b f.val := by
  change TBBand a b ((4 * f.val + x.val) / 4) ↔ TBBand a b f.val
  have hx := x.isLt
  have hz : (4 * f.val + x.val) / 4 = f.val := by omega
  rw [hz]

private theorem tbStableCross {n a b : Nat} {f g : Fin n} {hne : f ≠ g} {x y : Fin 4}
    (h : TBBand a b f.val ↔ TBBand a b g.val) :
    TBStable a b (tbCross f g hne x y) :=
  (tbBandPack a b f x).trans (h.trans (tbBandPack a b g y).symm)

private theorem tbStableLocal {n : Nat} (a b : Nat) (f : Fin n) (r : Fin 4) :
    TBStable a b (tbLocal f r) :=
  (tbBandPack a b f (tbSquare r).1).trans (tbBandPack a b f (tbSquare r).2).symm

private theorem tbStableArc {n s m t a b : Nat} {d x : Fin 4}
    {hn : 2 ≤ n} {hs : 2 ≤ s} {hb : s + (m - 1) ≤ n} {ht : t < m}
    (h : TBBand a b (if t = 0 then 0 else s + (t - 1)) ↔
      TBBand a b (if t + 1 = m then 1 else s + t)) :
    TBStable a b (tbArc n s m t d x hn hs hb ht) := by
  unfold tbArc
  apply tbStableCross
  exact h

private theorem tbBandFirst (k t a b : Nat) (hb : b < k) (ha' : t ≠ a) (hb' : t ≠ b) :
    TBBand a b (if t = 0 then 0 else 2 + (t - 1)) ↔
      TBBand a b (if t + 1 = k then 1 else 2 + t) := by
  split <;> (try split) <;> (unfold TBBand; omega)

private theorem tbMissIndex {k l : Nat} {a : Fin k} {e : Fin (2 * (4 * (k + l)))}
    (hlo : 4 * (k + l) ≤ e.val) (hmiss : ∀ x, e ≠ arcOneId (l := l) a x) :
    (e.val - 4 * (k + l)) / 4 ≠ a.val := by
  intro h
  apply hmiss (tbLow (e.val - 4 * (k + l)))
  apply Fin.ext
  change e.val = 4 * (k + l) + 4 * a.val + (e.val - 4 * (k + l)) % 4
  have he := Nat.mod_add_div (e.val - 4 * (k + l)) 4
  omega

private theorem tbAlgStable {k l : Nat} (p q : Fin 4)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l)
    (a b : Fin k) (e : Fin (2 * (4 * (k + l))))
    (na : ∀ x, e ≠ arcOneId (l := l) a x) (nb : ∀ x, e ≠ arcOneId (l := l) b x) :
    TBStable a.val b.val (tbAlgEnds k l p q hk hl hkl e) := by
  unfold tbAlgEnds
  dsimp only
  split
  · apply tbStableCross
    change TBBand a.val b.val 0 ↔ TBBand a.val b.val 1
    unfold TBBand
    omega
  · split
    · apply tbStableLocal
    · split
      · apply tbStableLocal
      · split
        · apply tbStableLocal
        · split
          · apply tbStableArc
            exact tbBandFirst k _ a.val b.val b.isLt
              (tbMissIndex (by omega) na) (tbMissIndex (by omega) nb)
          · apply tbStableArc
            have hb := b.isLt
            split <;> (try split) <;> (unfold TBBand; omega)

private theorem tbCycleConst {n : Nat} (hn : 0 < n) (P : Fin n → Prop)
    (hs : ∀ t, P t ↔ P (cycNext hn t)) (i : Fin n) : P ⟨0, hn⟩ ↔ P i := by
  have aux (t : Nat) : ∀ ht : t < n, P ⟨0, hn⟩ ↔ P ⟨t, ht⟩ := by
    induction t with
    | zero =>
      intro _
      exact Iff.rfl
    | succ t ih =>
      intro ht
      have ht₀ : t < n := by omega
      have he : cycNext hn (⟨t, ht₀⟩ : Fin n) = ⟨t + 1, ht⟩ :=
        Fin.ext (Nat.mod_eq_of_lt ht)
      have h := hs (⟨t, ht₀⟩ : Fin n)
      rw [he] at h
      exact (ih ht₀).trans h
  exact aux i.val i.isLt

private theorem tbHitPair {k l p q : Nat}
    {hk : 1 ≤ k} {hl : 1 ≤ l} {hkl : 5 ≤ k + l} {hp : p < 4} {hq : q < 4}
    (w : EdgeIdTwoDecomp (FGraphAlg k l p q hk hl hkl hp hq)) (c : Fin 2)
    (a b : Fin k) (hab : a.val < b.val) :
    ArcOneHit (l := l) (w.edges c) a ∨ ArcOneHit (l := l) (w.edges c) b := by
  classical
  by_cases ha : ArcOneHit (l := l) (w.edges c) a
  · exact Or.inl ha
  by_cases hb : ArcOneHit (l := l) (w.edges c) b
  · exact Or.inr hb
  exfalso
  have hn : 0 < 4 * (k + l) := by omega
  have hs (t : Fin (4 * (k + l))) :
      TBBandV a.val b.val (w.verts c t) ↔
        TBBandV a.val b.val (w.verts c (cycNext hn t)) := by
    have he := tbAlgStable ⟨p, hp⟩ ⟨q, hq⟩ hk hl hkl a b (w.edges c t)
      (fun x hx => ha ⟨t, x, hx⟩) (fun x hx => hb ⟨t, x, hx⟩)
    rcases (w.is_ham c).step_ends t with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
      exact he
    · rw [h₁, h₂]
      exact Iff.symm he
  let f : Fin (k + l) := ⟨2 + a.val, by have h := b.isLt; omega⟩
  let z : Fin (k + l) := ⟨0, by omega⟩
  rcases (w.is_ham c).verts_bij.2 (tbPack f 0) with ⟨u, hu⟩
  rcases (w.is_ham c).verts_bij.2 (tbPack z 0) with ⟨v, hv⟩
  have hconst := tbCycleConst hn (fun t => TBBandV a.val b.val (w.verts c t)) hs
  have hio : TBBandV a.val b.val (tbPack f 0) ↔ TBBandV a.val b.val (tbPack z 0) := by
    simpa only [hu, hv] using (hconst u).symm.trans (hconst v)
  have hin : TBBand a.val b.val f.val := by
    change 2 + a.val ≤ 2 + a.val ∧ 2 + a.val < 2 + b.val
    omega
  have hout := (tbBandPack a.val b.val z 0).mp
    (hio.mp ((tbBandPack a.val b.val f 0).mpr hin))
  change 2 + a.val ≤ 0 ∧ 0 < 2 + b.val at hout
  omega

theorem mixed_cut_exists {k l p q : Nat}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) (hp : p < 4) (hq : q < 4)
    (h₃ : 3 ≤ k) (w : EdgeIdTwoDecomp (FGraphAlg k l p q hk hl hkl hp hq)) :
    ∃ a : Fin k, ArcOneHit (l := l) (w.edges 0) a ∧ ArcOneHit (l := l) (w.edges 1) a := by
  classical
  let u : Fin k := ⟨0, by omega⟩
  let v : Fin k := ⟨1, by omega⟩
  let z : Fin k := ⟨2, h₃⟩
  have huv : u.val < v.val := (by decide : 0 < 1)
  have huz : u.val < z.val := (by decide : 0 < 2)
  have hvz : v.val < z.val := (by decide : 1 < 2)
  by_cases ru : ArcOneHit (l := l) (w.edges 0) u
  · by_cases bu : ArcOneHit (l := l) (w.edges 1) u
    · exact ⟨u, ru, bu⟩
    · rcases tbHitPair w 0 v z hvz with rv | rz
      · exact ⟨v, rv, (tbHitPair w 1 u v huv).resolve_left bu⟩
      · exact ⟨z, rz, (tbHitPair w 1 u z huz).resolve_left bu⟩
  · rcases tbHitPair w 1 v z hvz with bv | bz
    · exact ⟨v, (tbHitPair w 0 u v huv).resolve_left ru, bv⟩
    · exact ⟨z, (tbHitPair w 0 u z huz).resolve_left ru, bz⟩

/-
Each lane has one list in the first square. The list in the second
square is its reverse. Complementary masks use the same four lists,
since only the names of the colours have changed.
-/

private def tbSingletonHalf (d x : Nat) : List Nat :=
  let y := x ^^^ d
  let ys : List Nat :=
    if y = 0 then [0, 2, 3, 1] else if y = 1 then [1, 0] else [y]
  ys.map (fun t => t ^^^ d)

private def tbHalf (m x : Nat) : List Nat :=
  if m = 1 ∨ m = 14 then tbSingletonHalf 0 x
  else if m = 2 ∨ m = 13 then tbSingletonHalf 1 x
  else if m = 4 ∨ m = 11 then tbSingletonHalf 2 x
  else if m = 8 ∨ m = 7 then tbSingletonHalf 3 x
  else if m = 9 ∨ m = 6 then
    if x = 0 then [0, 1] else if x = 1 then [1, 3]
    else if x = 2 then [2, 0] else [3, 2]
  else if m = 3 ∨ m = 12 then
    if x = 0 then [0, 2, 3] else if x = 3 then [3, 1, 0] else [x]
  else
    if x = 0 then [0, 1, 3] else if x = 3 then [3, 2, 0] else [x]

def twoLayerRoute (mask : Fin 16) (x : Nat) : List Nat :=
  let ys := tbHalf mask.val x
  ys ++ ys.reverse.map (fun t => 4 + t)

def tbRoutedVertices (m : Fin 16) (b : Bool) : List Nat :=
  ((List.range 4).filter (fun x => (((m.val / (2 ^ x)) % 2 == 1) == b))).flatMap
    (twoLayerRoute m)

def tbRoutedEdges (m : Fin 16) : List (Nat × Nat) :=
  (List.range 4).flatMap fun x =>
    let ys := twoLayerRoute m x
    (ys.zip (ys.drop 1)).map fun uv =>
      if uv.1 ≤ uv.2 then uv else (uv.2, uv.1)

def tbRequiredEdge (e : Fin 12) : Nat × Nat :=
  let s := tbSquare (tbLow e.val)
  if e.val < 4 then (s.1.val, s.2.val)
  else if e.val < 8 then (4 + s.1.val, 4 + s.2.val)
  else (e.val - 8, 4 + (e.val - 8))

def TwoLayerCertificate (m : Fin 16) : Prop :=
  (∀ x : Fin 4, (twoLayerRoute m x.val).head? = some x.val ∧
    (twoLayerRoute m x.val).getLast? = some (4 + x.val)) ∧
  (∀ b : Bool, (tbRoutedVertices m b).length = 8 ∧
    ∀ y : Fin 8, (tbRoutedVertices m b).count y.val = 1) ∧
  (tbRoutedEdges m).length = 12 ∧
  ∀ e : Fin 12, (tbRoutedEdges m).count (tbRequiredEdge e) = 1

theorem two_layer_certificates :
    ∀ m : Fin 16, 0 < m.val → m.val < 15 → TwoLayerCertificate m := by
  unfold TwoLayerCertificate
  decide

theorem arc_length_induction (P : Nat → Nat → Prop)
    (hseed : ∀ i j, IsSeedPair i j → P i j)
    (hsym : ∀ i j, P i j → P j i)
    (hgrow : ∀ i j, 3 ≤ i → 1 ≤ j → 5 ≤ i + j → P i j → P (i + 2) j)
    (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l) : P k l := by
  have go (t : Nat) :
      ∀ i j : Nat, i + j = t → 1 ≤ i → 1 ≤ j → 5 ≤ t → P i j := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro i j hij hi hj ht
      by_cases hI : 5 ≤ i ∧ 7 ≤ t
      · have h := ih ((i - 2) + j) (by omega) (i - 2) j rfl (by omega) hj (by omega)
        have h' := hgrow (i - 2) j (by omega) hj (by omega) h
        have he : i - 2 + 2 = i := by omega
        simpa only [he] using h'
      · by_cases hJ : 5 ≤ j ∧ 7 ≤ t
        · have h := ih ((j - 2) + i) (by omega) (j - 2) i rfl (by omega) hi (by omega)
          have h' := hgrow (j - 2) i (by omega) hi (by omega) h
          have he : j - 2 + 2 = j := by omega
          rw [he] at h'
          exact hsym j i h'
        · by_cases ho : i ≤ j
          · apply hseed
            unfold IsSeedPair
            omega
          · apply hsym j i
            apply hseed
            unfold IsSeedPair
            omega
  exact go (k + l) k l rfl hk hl hkl

/-
The type of the bundle constructor takes arbitrary maps. Unconditionally
using the raw cut endpoints is impossible: a constant map with shift zero
would force a loop. The guard below changes the target fibre only on a
cut with repeated base vertices; for a bijection it never fires.
-/

theorem unguarded_cut_impossible :
    ¬ (∀ (D : Fin 5 → Fin 5) (gD : Fin 5 → Fin 4),
      ∃ (G : EdgeIdGraph 20 60) (e : Fin 60),
        SameUndirEdge (tbPack (D 0) 0) (tbPack (D 1) (tbXor 0 (gD 0)))
          (G.ends e).1 (G.ends e).2) := by
  intro h
  rcases h (fun _ => 0) (fun _ => 0) with ⟨G, e, he⟩
  have hz : SameUndirEdge (tbPack (n := 5) 0 0) (tbPack (n := 5) 0 0)
      (G.ends e).1 (G.ends e).2 := he
  rcases hz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact G.no_loops e (h₁.symm.trans h₂)
  · exact G.no_loops e (h₂.symm.trans h₁)

theorem tbNextNe {n : Nat} (hn : 2 ≤ n) (t : Fin n) :
    t ≠ cycNext (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) t := by
  intro h
  have hv : t.val = (t.val + 1) % n := congrArg Fin.val h
  have ht := t.isLt
  by_cases hlt : t.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have he : t.val + 1 = n := by omega
    rw [he, Nat.mod_self] at hv
    omega

def tbLift {N : Nat} (hN : 5 ≤ N) (P : Fin N → Fin N) (g : Fin N → Fin 4)
    (t : Fin N) (x : Fin 4) : TBEnds (4 * N) :=
  let t' := cycNext (by omega : 0 < N) t
  if h : P t = P t' then
    tbCross (P t) (cycNext (by omega) (P t)) (tbNextNe (by omega) (P t)) x (tbXor x (g t))
  else
    tbCross (P t) (P t') h x (tbXor x (g t))

theorem tbLiftEq {N : Nat} (hN : 5 ≤ N) (P : Fin N → Fin N) (hP : IsBijective P)
    (g : Fin N → Fin 4) (t : Fin N) (x : Fin 4) :
    (tbLift hN P g t x).val =
      (tbPack (P t) x, tbPack (P (cycNext (by omega : 0 < N) t)) (tbXor x (g t))) := by
  unfold tbLift
  dsimp only
  split
  · rename_i he
    exact False.elim ((tbNextNe (by omega) t) (hP.1 _ _ he))
  · rfl

def tbBundleEnds (N : Nat) (hN : 5 ≤ N) (C D : Fin N → Fin N)
    (gC gD : Fin N → Fin 4) (e : Fin (3 * (4 * N))) : TBEnds (4 * N) :=
  let t : Fin N := ⟨(e.val / 4) % N, Nat.mod_lt _ (by omega)⟩
  let x := tbLow e.val
  if e.val < 4 * N then tbLocal t x
  else if e.val < 2 * (4 * N) then tbLift hN C gC t x
  else tbLift hN D gD t x

def twistedBundleGraph (N : Nat) (hN : 5 ≤ N) (C D : Fin N → Fin N)
    (gC gD : Fin N → Fin 4) : EdgeIdGraph (4 * N) (3 * (4 * N)) where
  ends := fun e => (tbBundleEnds N hN C D gC gD e).val
  no_loops := fun e => (tbBundleEnds N hN C D gC gD e).property

def twoPairSteps (A : FinAbelianGroup) (a b : Fin A.order) (r : Fin 4) : Fin A.order :=
  if r.val = 0 then a else if r.val = 1 then A.neg a
  else if r.val = 2 then b else A.neg b

def tbPairEnds (A : FinAbelianGroup) (a b : Fin A.order)
    (ha : a ≠ A.zero) (hb : b ≠ A.zero) (e : Fin (2 * A.order)) : TBEnds A.order :=
  let v : Fin A.order := ⟨e.val % A.order, Nat.mod_lt _ A.order_pos⟩
  let d := if e.val < A.order then a else b
  have hd : d ≠ A.zero := by
    dsimp only [d]
    split <;> assumption
  ⟨(v, A.add v d), fun h => hd (A.add_left_cancel (h.symm.trans (A.add_zero v).symm))⟩

def twoPairEdgeGraph (A : FinAbelianGroup) (a b : Fin A.order)
    (ha : a ≠ A.zero) (hb : b ≠ A.zero) : EdgeIdGraph A.order (2 * A.order) where
  ends := fun e => (tbPairEnds A a b ha hb e).val
  no_loops := fun e => (tbPairEnds A a b ha hb e).property

def BFM89Hypothesis : Prop :=
  ∀ (A : FinAbelianGroup) (a b : Fin A.order) (ha : a ≠ A.zero) (hb : b ≠ A.zero),
    A.add a a ≠ A.zero → A.add b b ≠ A.zero → a ≠ b → a ≠ A.neg b →
    (∀ x y : Fin A.order, CayleyReach A (twoPairSteps A a b) x y) →
    HasEdgeIdTwoDecomp (twoPairEdgeGraph A a b ha hb)

inductive ComplementMember (A : FinAbelianGroup) (S : SixRegCayley A) (c : Fin A.order) :
    Fin A.order → Prop where
  | zero : ComplementMember A S c A.zero
  | step {v : Fin A.order} (r : Fin 6) : ComplementMember A S c v →
      S.gens r ≠ c → S.gens r ≠ A.neg c →
      ComplementMember A S c (A.add v (S.gens r))

def SmallQuarticFibreHypothesis : Prop :=
  ∀ (A : FinAbelianGroup) (S : SixRegCayley A) (c : Fin A.order),
    (∃ r : Fin 6, S.gens r = c) → A.add c c ≠ A.zero →
    (∃ xs : Fin 16 → Fin A.order, ∀ v : Fin A.order, ComplementMember A S c v →
      ∃ t : Fin 16, xs t = v) →
    HasThreeHamiltonDecomp A S

end AlspachSixReg
