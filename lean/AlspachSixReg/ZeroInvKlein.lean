import AlspachSixReg.SpecGate
import AlspachSixReg.TwistedBundle
import AlspachSixReg.NoncyclicZeroInv
import AlspachSixReg.ZeroInvClosure
import AlspachSixReg.ZeroInvStripBridge

/-!
# Four-sheet vertical return

I did not complete `resolve_klein_quotient`. This partial module supplies the
small-fibre exit, the five-label separation test, and the vertical argument
for `strip_and_finish_to_decomp`. The signed physical chart, the disjoint
list of strip squares, and the two horizontal proofs still have to be
constructed from the target hypotheses.

The Klein argument in the supplied manuscript is at lines 691–725. The
inside and nested arguments belong to the order-two and cyclic order-four
quotients, respectively. Also, `baselineOrProperLayers` can choose its layer
direction separately from the direction witnessing `QuotientShape`.

For a concrete even-layer example, take A = C₁₀ × C₂ × C₂ and directions
a = (1,0,0), b = (1,1,0), c = (-1,0,1). Then d = 2, the horizontal subgroup
has order 20, and 2b + 2c = 0. With these signs the last path label equals
the first one. The inside-strip hypothesis fails at c.

The finite diagram check covered 3,608 choices of sheet size, offsets, and
layer count. Lean elaboration was not run.
-/

namespace AlspachSixReg.ZeroInv.Klein

open Closure Closure.Vertical StripBridge

/-- Both directions lie outside the kernel, and both doubles lie inside it. -/
theorem outside_and_doubles {A : FinAbelianGroup} {a b c : Fin A.order}
    (Q : DirectionQuotient A a) (C : QuotientChart Q.B tbXor)
    (hb : Q.proj b = C.elem 1) (hc : Q.proj c = C.elem 2) :
    (¬ CyclicMember A a b) ∧ (¬ CyclicMember A a c) ∧
      CyclicMember A a (A.add b b) ∧ CyclicMember A a (A.add c c) := by
  have outside {k : Fin 4} {v} (h : Q.proj v = C.elem k) (nz : k ≠ 0) :
      ¬ CyclicMember A a v := fun m =>
    nz (C.bijective.1 _ _ (h.symm.trans (((Q.kernel v).mp m).trans C.origin.symm)))
  have double {k : Fin 4} {v} (h : Q.proj v = C.elem k) :
      CyclicMember A a (A.add v v) := by
    have sq : ∀ j : Fin 4, tbXor j j = 0 := by decide
    apply (Q.kernel _).mpr
    rw [Q.add_eq, h, C.plus, sq, C.origin]
  exact ⟨outside hb (by decide), outside hc (by decide), double hb, double hc⟩

theorem small_fibre {A : FinAbelianGroup} {S : SixRegCayley A}
    (base : ZeroInvBaselines) (D : Directions A S) (a : Fin 3)
    (h : ∃ f : Fin 16 → Fin A.order,
      ∀ v, ComplementMember A S (D.dir a) v → ∃ i, f i = v) :
    HasThreeHamiltonDecomp A S := by
  obtain ⟨i, e⟩ := D.named a
  have nz : D.dir a ≠ A.zero := e ▸ S.gens_ne_zero i
  exact base.smallQuartic A S _ (D.named a) (fun h0 => D.free a ⟨nz, h0⟩) h

abbrev width (_ : Unit) : Nat := 4
abbrev Labels (O : Type) := Label Unit O width
abbrev Pieces (O : Type) (d : Nat) := Used Unit O width d

private theorem five : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  decide

private theorem four : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  decide

/-- The origins on the second and third sheets are their unique path labels. -/
def address {r : Nat} [NeZero r] (s l : Fin r) (p : Fin 5) : Fin 4 × Fin r :=
  match p.val with
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, s)
  | 3 => (2, 0)
  | _ => (0, l)

structure Sheets {O : Type} {r : Nat} [NeZero r] (s l : Fin r)
    (tw : Labels O → Labels O) where
  col : Fin 4 × Fin r → Labels O
  bij : IsBijective col
  path : ∀ p : Fin 5, col (address s l p) = .path () p
  wrap : ∀ k i, tw (col (k, i)) = col (k, cycNext i.pos i)

section Ends

variable {O : Type} {d : Nat}

def low (hd : 2 ≤ d) (z : Labels O) : Pieces O d :=
  index ((⟨0, by omega⟩, z) : Vertex Unit O width d)

def high (hd : 2 ≤ d) (z : Labels O) : Pieces O d :=
  index ((⟨d - 1, by omega⟩, z) : Vertex Unit O width d)

private theorem low_path (hd : 2 ≤ d) (p : Fin 5) :
    (low (O := O) hd (.path () p)).val =
      .inl ((), Strip.endClass .bottom 4 0 p.val) := rfl

private theorem high_path (hd : 2 ≤ d) (p : Fin 5) :
    (high (O := O) hd (.path () p)).val =
      .inl ((), Strip.endClass .top 4 (d % 2) p.val) :=
  top_piece (w := width) hd () p

private theorem ends_exhaust (hd : 2 ≤ d) (i : Pieces O d) :
    (∃ z, i = low hd z) ∨ (∃ z, i = high hd z) := by
  obtain ⟨_, ⟨⟨j, z⟩, rfl⟩⟩ := i
  cases z with
  | off o => exact .inl ⟨.off o, rfl⟩
  | path p k =>
    cases p
    by_cases h0 : j.val = 0
    · have eq : j = (⟨0, by omega⟩ : Fin d) := Fin.ext h0
      rw [eq]
      exact .inl ⟨.path () k, rfl⟩
    by_cases ht : j.val + 1 = d
    · have eq : j = (⟨d - 1, by omega⟩ : Fin d) := Fin.ext (by show j.val = d - 1; omega)
      rw [eq]
      exact .inr ⟨.path () k, rfl⟩
    · refine .inl ⟨.path () 4, Subtype.ext ?_⟩
      change Sum.inl ((), Strip.component d 4 (j.val, k.val)) =
        (Sum.inl ((), Strip.Component.through) : Sum (Unit × Strip.Component) O)
      simp only [Strip.component, ite_eq_right h0, ite_eq_right ht]

private theorem wrap_step (hd : 2 ≤ d) (tw : Labels O → Labels O) (z : Labels O) :
    Walk (Boundary tw) (high hd z) (low hd (tw z)) :=
  .edge ((boundary_iff (by omega : 0 < d) tw _ _).mpr ⟨z, rfl, rfl⟩)

end Ends

private theorem cyclic_steps {T : Type} {E : T → T → Prop} {r : Nat} [NeZero r]
    (v : Fin r → T) (step : ∀ i, Walk E (v i) (v (cycNext i.pos i))) :
    ∀ i, Walk E (v 0) (v i) := by
  have go (n : Nat) : ∀ hn : n < r, Walk E (v 0) (v ⟨n, hn⟩) := by
    induction n with
    | zero => intro hn; exact .stay _
    | succ n ih =>
      intro hn
      let i : Fin r := ⟨n, by omega⟩
      have en : cycNext i.pos i = (⟨n + 1, hn⟩ : Fin r) :=
        Fin.ext (Nat.mod_eq_of_lt hn)
      exact .join (ih i.isLt) (en ▸ step i)
  exact fun i => go i.val i.isLt

/-- Cutting the through connection at the origin of one sheet leaves an
    interval from the top origin to the bottom origin. -/
private theorem one_cut {T : Type} {E : T → T → Prop} {r : Nat} [NeZero r]
    (bot top : Fin r → T)
    (step : ∀ i, Walk E (top i) (bot (cycNext i.pos i)))
    (straight : ∀ i, i ≠ 0 → bot i = top i) :
    ∀ i, Walk E (top 0) (bot i) := by
  have toTop (n : Nat) : ∀ hn : n < r, Walk E (top 0) (top ⟨n, hn⟩) := by
    induction n with
    | zero => intro hn; exact .stay _
    | succ n ih =>
      intro hn
      let i : Fin r := ⟨n, by omega⟩
      let j : Fin r := ⟨n + 1, hn⟩
      have ne : j ≠ 0 := by
        intro e
        have bad : n + 1 = 0 := congrArg Fin.val e
        omega
      have en : cycNext i.pos i = j := Fin.ext (Nat.mod_eq_of_lt hn)
      rw [← straight j ne]
      exact .join (ih i.isLt) (en ▸ step i)
  intro i
  by_cases iz : i = 0
  · subst i
    have hr := Nat.pos_of_neZero r
    let j : Fin r := ⟨r - 1, by omega⟩
    have last : cycNext j.pos j = 0 := by
      apply Fin.ext
      change (r - 1 + 1) % r = 0
      rw [show r - 1 + 1 = r by omega, Nat.mod_self]
    exact .join (toTop j.val j.isLt) (last ▸ step j)
  · rw [straight i iz]
    exact toTop i.val i.isLt

section Returns

variable {O : Type} {r : Nat} [NeZero r] {s l : Fin r} {tw : Labels O → Labels O}

private theorem unmarked (M : Sheets s l tw) (k : Fin 4) (i : Fin r)
    (x : k = 0 → i ≠ 0 ∧ i ≠ s ∧ i ≠ l)
    (y : k = 1 → i ≠ 0) (z : k = 2 → i ≠ 0) :
    ∃ o, M.col (k, i) = .off o := by
  cases h : M.col (k, i) with
  | off o => exact ⟨o, rfl⟩
  | path u p =>
    cases u
    have e := M.bij.1 _ _ (h.trans (M.path p).symm)
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    rcases five p with rfl | rfl | rfl | rfl | rfl
    · exact False.elim ((x a).1 b)
    · exact False.elim (y a b)
    · exact False.elim ((x a).2.1 b)
    · exact False.elim (z a b)
    · exact False.elim ((x a).2.2 b)

def fourth (M : Sheets s l tw) {d : Nat} (i : Pieces O d) : Prop :=
  match i.val with
  | .inl _ => False
  | .inr o => ∃ j, M.col (3, j) = .off o

theorem fourth_index (M : Sheets s l tw) {d : Nat} (u : Fin d)
    (k : Fin 4) (i : Fin r) :
    fourth M (index (u, M.col (k, i))) ↔ k = 3 := by
  cases h : M.col (k, i) with
  | off o =>
    change (∃ j, M.col (3, j) = .off o) ↔ k = 3
    exact ⟨fun ⟨j, e⟩ => congrArg Prod.fst (M.bij.1 _ _ (h.trans e.symm)),
      fun e => ⟨i, e ▸ h⟩⟩
  | path p t =>
    change False ↔ k = 3
    refine ⟨False.elim, fun e => ?_⟩
    subst k
    obtain ⟨o, ho⟩ := unmarked M 3 i
      (fun h => False.elim ((by decide : (3 : Fin 4) ≠ 0) h))
      (fun h => False.elim ((by decide : (3 : Fin 4) ≠ 1) h))
      (fun h => False.elim ((by decide : (3 : Fin 4) ≠ 2) h))
    rw [h] at ho
    cases ho

private theorem fourth_stable (M : Sheets s l tw) {d : Nat} (hd : 2 ≤ d)
    {u v : Pieces O d} (w : Walk (Boundary tw) u v) : fourth M u ↔ fourth M v := by
  induction w with
  | stay => exact Iff.rfl
  | edge e =>
    obtain ⟨z, hz, ht⟩ := (boundary_iff (by omega : 0 < d) tw _ _).mp e
    obtain ⟨⟨k, i⟩, rfl⟩ := M.bij.2 z
    rw [← hz, ← ht, M.wrap]
    exact (fourth_index M _ k i).trans (fourth_index M _ k _).symm
  | back _ h => exact h.symm
  | join _ _ h j => exact h.trans j

/-- Boundary connectivity for both layer parities, using the actual wrap. -/
theorem boundary_components (M : Sheets s l tw) {d : Nat} (hd : 2 ≤ d)
    (hs : 0 < s.val) (hsl : s.val < l.val) (u v : Pieces O d) :
    Walk (Boundary tw) u v ↔ (fourth M u ↔ fourth M v) := by
  let E := Boundary (d := d) tw
  let bot (k : Fin 4) (i : Fin r) := low hd (M.col (k, i))
  let top (k : Fin 4) (i : Fin r) := high hd (M.col (k, i))
  have across (k : Fin 4) (i : Fin r) : Walk E (top k i) (bot k (cycNext i.pos i)) := by
    simpa only [E, top, bot, M.wrap] using wrap_step hd tw (M.col (k, i))
  have straight (k : Fin 4) (i : Fin r)
      (x : k = 0 → i ≠ 0 ∧ i ≠ s ∧ i ≠ l)
      (y : k = 1 → i ≠ 0) (z : k = 2 → i ≠ 0) : bot k i = top k i := by
    obtain ⟨o, h⟩ := unmarked M k i x y z
    change low hd (M.col (k, i)) = high hd (M.col (k, i))
    rw [h] <;> rfl
  have side (k : Fin 4) (away : k ≠ 0) (i : Fin r) :
      Walk E (top k 0) (bot k i) :=
    one_cut (bot k) (top k) (across k) (fun j nz => straight k j
      (fun h => False.elim (away h)) (fun _ => nz) (fun _ => nz)) i
  have lower (p : Fin 5) :
      (bot (address s l p).1 (address s l p).2).val =
        .inl ((), Strip.endClass .bottom 4 0 p.val) := by
    change (low hd (M.col (address s l p))).val = _
    exact (congrArg (fun z => (low hd z).val) (M.path p)).trans (low_path hd p)
  have upper (p : Fin 5) (m : Nat) (par : d % 2 = m) :
      (top (address s l p).1 (address s l p).2).val =
        .inl ((), Strip.endClass .top 4 m p.val) := by
    change (high hd (M.col (address s l p))).val = _
    rw [M.path, high_path, par]
  have xy : bot 0 0 = bot 1 0 := Subtype.ext ((lower 0).trans (lower 1).symm)
  have zv : bot 0 s = bot 2 0 := Subtype.ext ((lower 2).trans (lower 3).symm)
  have byY : Walk E (bot 0 0) (top 1 0) := xy.symm ▸ Walk.back (side 1 (by decide) 0)
  have byZ : Walk E (bot 0 s) (top 2 0) := zv.symm ▸ Walk.back (side 2 (by decide) 0)
  have active (i : Fin r) : Walk E (bot 0 0) (bot 0 i) := by
    by_cases par : d % 2 = 0
    · have yy : top 1 0 = top 0 0 := Subtype.ext ((upper 1 0 par).trans (upper 0 0 par).symm)
      have zz : top 2 0 = top 0 s := Subtype.ext ((upper 3 0 par).trans (upper 2 0 par).symm)
      have through : bot 0 l = top 0 l := Subtype.ext ((lower 4).trans (upper 4 0 par).symm)
      refine cyclic_steps (bot 0) ?_ i
      intro j
      refine Walk.join ?_ (across 0 j)
      by_cases j0 : j = 0
      · subst j
        exact yy ▸ byY
      by_cases js : j = s
      · subst j
        exact zz ▸ byZ
      by_cases jl : j = l
      · subst j
        rw [through]
        exact .stay _
      have same := straight 0 j (fun _ => ⟨j0, js, jl⟩)
        (fun h => False.elim ((by decide : (0 : Fin 4) ≠ 1) h))
        (fun h => False.elim ((by decide : (0 : Fin 4) ≠ 2) h))
      rw [same]
      exact .stay _
    · have odd : d % 2 = 1 := by omega
      have yz : top 1 0 = top 0 s := Subtype.ext ((upper 1 1 odd).trans (upper 2 1 odd).symm)
      have zw : top 2 0 = top 0 l := Subtype.ext ((upper 3 1 odd).trans (upper 4 1 odd).symm)
      have wx : bot 0 l = top 0 0 := Subtype.ext ((lower 4).trans (upper 0 1 odd).symm)
      have step (j : Fin r) : Walk E (bot 0 j) (bot 0 (threeReturn s l j)) := by
        by_cases j0 : j.val = 0
        · have hj : j = 0 := Fin.ext j0
          subst j
          change Walk E (bot 0 0) (bot 0 (cycNext s.pos s))
          exact .join (yz ▸ byY) (across 0 s)
        by_cases js : j = s
        · subst j
          rw [threeReturn, ite_eq_right j0, ite_eq_left rfl]
          exact .join (zw ▸ byZ) (across 0 l)
        by_cases jl : j = l
        · subst j
          rw [threeReturn, ite_eq_right j0, ite_eq_right js, ite_eq_left rfl, wx]
          exact across 0 0
        rw [threeReturn, ite_eq_right j0, ite_eq_right js, ite_eq_right jl]
        have same := straight 0 j (fun _ => ⟨fun e => j0 (congrArg Fin.val e), js, jl⟩)
          (fun h => False.elim ((by decide : (0 : Fin 4) ≠ 1) h))
          (fun h => False.elim ((by decide : (0 : Fin 4) ≠ 2) h))
        exact same.symm ▸ across 0 j
      exact StripBridge.mapWalk (bot 0)
        (fun {j k} e => (show threeReturn s l j = k from e) ▸ step j)
        (threeReturnConnected s l hs hsl 0 i)
  let root (k : Fin 4) := if k = 3 then bot 3 0 else bot 0 0
  have reach (k : Fin 4) (j : Fin r) : Walk E (root k) (bot k j) := by
    rcases four k with rfl | rfl | rfl | rfl
    · exact active j
    · exact .join byY (side 1 (by decide) j)
    · exact .join (active s) (.join byZ (side 2 (by decide) j))
    · exact .join (.back (side 3 (by decide) 0)) (side 3 (by decide) j)
  have span (i : Pieces O d) :
      ∃ k : Fin 4, (fourth M i ↔ k = 3) ∧ Walk E (root k) i := by
    rcases ends_exhaust hd i with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;>
      obtain ⟨⟨k, j⟩, rfl⟩ := M.bij.2 z
    · exact ⟨k, fourth_index M _ k j, reach k j⟩
    · exact ⟨k, fourth_index M _ k j, .join (reach k _) (.back (across k j))⟩
  refine ⟨fourth_stable M hd, fun eq => ?_⟩
  obtain ⟨i, ei, wi⟩ := span u
  obtain ⟨j, ej, wj⟩ := span v
  have same : (i = 3) ↔ (j = 3) := ei.symm.trans (eq.trans ej)
  have h : root i = root j := by
    by_cases e : i = 3
    · simp only [root, ite_eq_left e, ite_eq_left (same.mp e)]
    · simp only [root, ite_eq_right e, ite_eq_right (fun t => e (same.mpr t))]
  exact .join (.back wi) (h.symm ▸ wj)

end Returns

section Columns

variable {r : Nat} [NeZero r] (s l : Fin r)

abbrev Coord (r : Nat) := Fin 4 × Fin r

abbrev OffPath :=
  {z : Coord r // ∀ p : Fin 5, address s l p ≠ z}

private def unpack : Labels (OffPath s l) → Coord r
  | .path _ p => address s l p
  | .off z => z.val

noncomputable def pack (z : Coord r) : Labels (OffPath s l) := by
  classical
  exact if h : ∃ p : Fin 5, address s l p = z then .path () (Classical.choose h)
    else .off ⟨z, fun p e => h ⟨p, e⟩⟩

private theorem unpack_pack (z : Coord r) : unpack s l (pack s l z) = z := by
  classical
  unfold pack
  split
  · rename_i h
    exact Classical.choose_spec h
  · rfl

private theorem pack_path (inj : Function.Injective (address s l)) (p : Fin 5) :
    pack s l (address s l p) = .path () p := by
  classical
  have h : ∃ q : Fin 5, address s l q = address s l p := ⟨p, rfl⟩
  unfold pack
  rw [dite_eq_left h]
  exact congrArg (fun j => (Label.path () j : Labels (OffPath s l)))
    (inj (Classical.choose_spec h))

private theorem pack_unpack (inj : Function.Injective (address s l)) (z : Labels (OffPath s l)) :
    pack s l (unpack s l z) = z := by
  classical
  cases z with
  | path p j => cases p; exact pack_path s l inj j
  | off o =>
    have miss : ¬ ∃ p : Fin 5, address s l p = o.val := fun ⟨p, h⟩ => o.property p h
    change pack s l o.val = .off o
    unfold pack
    rw [dite_eq_right miss]

private theorem addr_inj (hs : 0 < s.val) (hsl : s.val < l.val) :
    Function.Injective (address s l) := by
  have s0 : s ≠ 0 := fun e => (Nat.ne_of_gt hs) (congrArg Fin.val e)
  have l0 : l ≠ 0 := fun e => (Nat.ne_of_gt (Nat.lt_trans hs hsl)) (congrArg Fin.val e)
  have ne : s ≠ l := fun e => (Nat.ne_of_lt hsl) (congrArg Fin.val e)
  intro p q h
  rcases five p with rfl | rfl | rfl | rfl | rfl <;>
    rcases five q with rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | rfl
    | exact False.elim ((by decide : (0 : Fin 4) ≠ 1) (congrArg Prod.fst h))
    | exact False.elim ((by decide : (1 : Fin 4) ≠ 0) (congrArg Prod.fst h))
    | exact False.elim ((by decide : (0 : Fin 4) ≠ 2) (congrArg Prod.fst h))
    | exact False.elim ((by decide : (2 : Fin 4) ≠ 0) (congrArg Prod.fst h))
    | exact False.elim ((by decide : (1 : Fin 4) ≠ 2) (congrArg Prod.fst h))
    | exact False.elim ((by decide : (2 : Fin 4) ≠ 1) (congrArg Prod.fst h))
    | exact False.elim (s0 (congrArg Prod.snd h).symm)
    | exact False.elim (s0 (congrArg Prod.snd h))
    | exact False.elim (l0 (congrArg Prod.snd h).symm)
    | exact False.elim (l0 (congrArg Prod.snd h))
    | exact False.elim (ne (congrArg Prod.snd h))
    | exact False.elim (ne (congrArg Prod.snd h).symm)

def advanceCol (z : Coord r) : Coord r := (z.1, cycNext z.2.pos z.2)

variable {A : FinAbelianGroup} {S : SixRegCayley A} {a : Fin A.order}
variable (L : LayerChart A S a)

/-- Each sheet uses the actual closing translation as its successor. -/
structure Grid (L : LayerChart A S a) (r : Nat) where
  label : Coord r → HLabel A S a
  bij : IsBijective label
  step : ∀ z, (label (advanceCol z)).val = A.add (label z).val (multiple A a L.d)

noncomputable def columns (G : Grid L r) (hs : 0 < s.val) (hsl : s.val < l.val) :
    StripBridge.Columns L width (OffPath s l) where
  cols z := G.label (unpack s l z)
  bij := IsBijective.comp G.bij
    ⟨fun x y h => (pack_unpack s l (addr_inj s l hs hsl) x).symm.trans
        ((congrArg (pack s l) h).trans (pack_unpack s l (addr_inj s l hs hsl) y)),
      fun z => ⟨pack s l z, unpack_pack s l z⟩⟩
  twist z := pack s l (advanceCol (unpack s l z))
  shift z := by
    change (G.label (unpack s l (pack s l _))).val = _
    rw [unpack_pack]
    exact G.step _

noncomputable def sheetChart (G : Grid L r) (hs : 0 < s.val) (hsl : s.val < l.val) :
    Sheets s l (columns s l L G hs hsl).twist where
  col := pack s l
  bij := ⟨fun x y h => (unpack_pack s l x).symm.trans
      ((congrArg (unpack s l) h).trans (unpack_pack s l y)),
    fun z => ⟨unpack s l z, pack_unpack s l (addr_inj s l hs hsl) z⟩⟩
  path := pack_path s l (addr_inj s l hs hsl)
  wrap := by
    intro k i
    change pack s l (advanceCol (unpack s l (pack s l (k, i)))) = _
    rw [unpack_pack] <;> rfl

end Columns

theorem small_of_grid {A : FinAbelianGroup} {S : SixRegCayley A}
    (base : ZeroInvBaselines) (D : Directions A S) (i : Fin 3)
    {L : LayerChart A S (D.dir i)} {r : Nat} (G : Grid L r) (hr : r ≤ 4) :
    HasThreeHamiltonDecomp A S := by
  obtain ⟨⟨_, j⟩, _⟩ := G.bij.2 ⟨A.zero, .zero⟩
  have hp := j.pos
  let f (k : Fin 16) :=
    (G.label (⟨k.val / 4, by have := k.isLt; omega⟩,
      ⟨(k.val % 4) % r, Nat.mod_lt _ hp⟩)).val
  apply small_fibre base D i
  refine ⟨f, fun x hx => ?_⟩
  obtain ⟨⟨k, m⟩, h⟩ := G.bij.2 ⟨x, hx⟩
  have hm := m.isLt
  have hk := k.isLt
  let n : Fin 16 := ⟨4 * k.val + m.val, by omega⟩
  have e₁ : n.val / 4 = k.val := by dsimp [n]; omega
  have e₂ : (n.val % 4) % r = m.val := by
    rw [show n.val % 4 = m.val by dsimp [n]; omega, Nat.mod_eq_of_lt hm]
  have posEq : (⟨n.val / 4, by have := n.isLt; omega⟩,
      ⟨(n.val % 4) % r, Nat.mod_lt _ hp⟩) = ((k, m) : Coord r) :=
    Prod.ext (Fin.ext e₁) (Fin.ext e₂)
  exact ⟨n, (congrArg (fun p => (G.label p).val) posEq).trans (congrArg Subtype.val h)⟩

section PathLabels

variable {A : FinAbelianGroup} {S : SixRegCayley A}

/-- With signed directions the strip-tail origin gives five distinct labels. -/
theorem choose_path (D : Directions A S) {a b c : Fin 3}
    (L : LayerChart A S (D.dir a)) (Q : DirectionQuotient A (D.dir a))
    (K : QuotientChart Q.B tbXor) (hb : Q.proj (D.dir b) = K.elem 1)
    (hc : Q.proj (D.dir c) = K.elem 2) {r : Nat} (hr : 5 ≤ r)
    (inj : Function.Injective (fun i : Fin r => multiple A (multiple A (D.dir a) L.d) i.val))
    (long : A.add (A.add (D.dir b) (D.dir b)) (A.add (D.dir c) (D.dir c)) ≠ A.zero) :
    ∃ x : HLabel A S (D.dir a),
      let y := A.add x.val (D.dir b)
      let z := A.add x.val (A.add (D.dir b) (D.dir b))
      let v := A.add z (D.dir c)
      let w := A.add z (A.add (D.dir c) (D.dir c))
      [x.val, y, z, v, w].Nodup ∧
      (∀ p ∈ [x.val, y], p ≠ A.zero ∧ p ≠ D.dir c ∧ p ≠ D.dir b ∧ p ≠ A.add (D.dir b) (D.dir c)) ∧
      (∀ p ∈ [z, v], p ≠ A.zero ∧ p ≠ D.dir b ∧ p ≠ A.add (D.dir b) (D.dir b)) ∧
      (∀ p ∈ [x.val, y, z, v, w], p ≠ D.dir b ∧ p ≠ A.add (D.dir b) (D.dir c)) := by
  let t := multiple A (D.dir a) L.d
  let U (j : Fin r) := multiple A t j.val
  have mem (j : Fin r) := (L.intersection (U j)).mpr
    ((memberIffMultiple A t (U j)).mpr ⟨j.val, rfl⟩)
  obtain ⟨j, bt, ct, avoidFinish, _, _⟩ := kleinStripTails Q K hb hc hr U inj (fun j => (mem j).2)
  let x := U j
  let y := A.add x (D.dir b)
  let z := A.add x (A.add (D.dir b) (D.dir b))
  let v := A.add z (D.dir c)
  let w := A.add z (A.add (D.dir c) (D.dir c))
  have nz (k : Fin 3) : A.add (D.dir k) (D.dir k) ≠ A.zero := by
    obtain ⟨m, em⟩ := D.named k
    exact fun h => D.free k ⟨em ▸ S.gens_ne_zero m, h⟩
  have moved (u d : Fin A.order) (h : d ≠ A.zero) : u ≠ A.add u d :=
    fun e => h (A.add_left_cancel ((A.add_zero u).trans e)).symm
  have xz : x ≠ z := moved _ _ (nz b)
  have zw : z ≠ w := moved _ _ (nz c)
  have xw : x ≠ w := by
    change x ≠ A.add (A.add x (A.add (D.dir b) (D.dir b))) (A.add (D.dir c) (D.dir c))
    rw [A.add_assoc]
    exact moved _ _ long
  have px : Q.proj x = K.elem 0 := ((Q.kernel _).mp (mem j).2).trans K.origin.symm
  have py : Q.proj y = K.elem 1 := by
    change Q.proj (A.add x (D.dir b)) = _
    rw [Q.add_eq, px, hb, K.plus]
    exact congrArg K.elem (by decide)
  have pz : Q.proj z = K.elem 0 := by
    change Q.proj (A.add x (A.add (D.dir b) (D.dir b))) = _
    simp only [Q.add_eq, px, hb, K.plus] <;> rfl
  have pv : Q.proj v = K.elem 2 := by
    change Q.proj (A.add z (D.dir c)) = _
    rw [Q.add_eq, pz, hc, K.plus]
    exact congrArg K.elem (by decide)
  have pw : Q.proj w = K.elem 0 := by
    change Q.proj (A.add z (A.add (D.dir c) (D.dir c))) = _
    simp only [Q.add_eq, pz, hc, K.plus] <;> rfl
  have diff {u h : Fin A.order} {i k : Fin 4} (p : Q.proj u = K.elem i)
      (q : Q.proj h = K.elem k) (ne : i ≠ k) : u ≠ h :=
    fun e => ne (K.bijective.1 _ _ (p.symm.trans ((congrArg Q.proj e).trans q)))
  refine ⟨⟨x, (mem j).1⟩, ?_, bt, ct, avoidFinish⟩
  change [x, y, z, v, w].Nodup
  simp [List.nodup_cons, xz, zw, xw, diff px py (by decide), diff px pv (by decide),
    diff py pz (by decide), diff py pv (by decide), diff py pw (by decide),
    diff pz pv (by decide), diff pv pw (by decide)]

end PathLabels

section FinishSquare

variable {A : FinAbelianGroup} {S : SixRegCayley A}

private theorem horizontal_member (D : Directions A S) {i j : Fin 3} (ne : i ≠ j) :
    ComplementMember A S (D.dir j) (D.dir i) := by
  obtain ⟨n, e⟩ := D.named i
  obtain ⟨p, m⟩ := D.distinct i j ne
  simpa only [A.zero_add, e] using
    (ComplementMember.step (A := A) (S := S) (c := D.dir j) n .zero
      (fun h => p (e.symm.trans h)) (fun h => m (e.symm.trans h)))

private theorem add_member {a x y : Fin A.order} (hx : ComplementMember A S a x)
    (hy : ComplementMember A S a y) : ComplementMember A S a (A.add x y) := by
  induction hy with
  | zero => simpa only [A.add_zero] using hx
  | step i _ p n ih =>
    rw [← A.add_assoc]
    exact .step i ih p n

private def Corner {n : Nat} {adj : Fin n → Fin n → Prop} {F : Factors adj}
    (q : Square F) (x : Fin n) := x = q.a ∨ x = q.b ∨ x = q.c ∨ x = q.d

private theorem corner_of_border {n : Nat} {adj : Fin n → Fin n → Prop} {F : Factors adj}
    {q : Square F} {x y : Fin n} (e : q.border x y) : Corner q x := by
  unfold Square.border at e
  unfold Corner
  grind

private theorem protect {a : Fin A.order} {L : LayerChart A S a} {O : Type}
    {C : StripBridge.Columns L width O} {F : Factors (CayleyAdj A S.gens)} {k : Fin 3}
    (q : Square F) (off : ∀ x, Corner q x → ∃ i o, x = C.point (i, .off o))
    {qs : List (Square F)} (B : StripList C k qs) : Protected q.border qs := by
  intro f mem x y eq ef
  obtain ⟨i, o, hx⟩ := off x (corner_of_border eq)
  obtain ⟨t, fit⟩ := B.placed f mem
  have clash (j : Fin L.d) (p : Unit) (v : Fin 5) :
      x ≠ C.point (j, .path p v) := by
    intro hit
    have same := C.pointBij.1 (i, .off o) (j, .path p v) (hx.symm.trans hit)
    have bad := congrArg Prod.snd same
    cases bad
  rcases corner_of_border ef with h | h | h | h
  · exact clash _ _ _ (h.trans fit.ll)
  · exact clash _ _ _ (h.trans fit.lr)
  · exact clash _ _ _ (h.trans fit.ur)
  · exact clash _ _ _ (h.trans fit.ul)

variable {O : Type} {r : Nat} [NeZero r] {s l : Fin r}
variable (D : Directions A S) {a b c : Fin 3} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
variable (L : LayerChart A S (D.dir a))
variable (C : StripBridge.Columns L width O) (M : Sheets s l C.twist)

noncomputable abbrev LayerFactors :=
  horizontalSquares D ab.symm ac.symm bc L (kleinOrigins D ab.symm L)

structure VerticalFinish (q : Square (LayerFactors D ab ac bc L)) : Prop where
  free : ∀ {qs : List (Square (LayerFactors D ab ac bc L))}, StripList C q.blue qs →
    Protected q.border qs
  pieces : ∃ lo hi : Vertex Unit O width L.d, C.point lo = q.b ∧ C.point hi = q.d ∧
    (¬ Walk (Boundary C.twist) (index lo) (index hi)) ∧
    ∀ u, Walk (Boundary C.twist) (index lo) u ∨ Walk (Boundary C.twist) (index hi) u

/-- The edge from sheet one to sheet three gives a protected finish square
    between the two physical components. -/
theorem vertical_finish (hd : 2 ≤ L.d) (Q : DirectionQuotient A (D.dir a))
    (K : QuotientChart Q.B tbXor)
    (hb : Q.proj (D.dir b) = K.elem 1) (hc : Q.proj (D.dir c) = K.elem 2)
    (tags : ∀ k i, Q.proj (C.cols (M.col (k, i))).val = K.elem k)
    (avoid : (C.cols (M.col (1, 0))).val ≠ D.dir b)
    (hs : 0 < s.val) (hsl : s.val < l.val) :
    ∃ q : Square (LayerFactors D ab ac bc L), q.red = b ∧ q.blue = a ∧
      VerticalFinish D ab ac bc L C q := by
  obtain ⟨q, red, blue, ll, lr, ur, ul⟩ := kleinFinishBeforeStrip D ab.symm ac.symm bc L hd
  let Y : HLabel A S (D.dir a) := ⟨D.dir b, horizontal_member D ab.symm⟩
  let W : HLabel A S (D.dir a) := ⟨A.add (D.dir b) (D.dir c),
    add_member (horizontal_member D ab.symm) (horizontal_member D ac.symm)⟩
  have locate (h : HLabel A S (D.dir a)) (k : Fin 4) (tag : Q.proj h.val = K.elem k) :
      ∃ j : Fin r, C.cols (M.col (k, j)) = h := by
    obtain ⟨z, hz⟩ := C.bij.2 h
    obtain ⟨⟨p, j⟩, ej⟩ := M.bij.2 z
    have e := (congrArg C.cols ej).trans hz
    have pk := K.bijective.1 p k ((tags p j).symm.trans
      ((congrArg (fun u : HLabel A S (D.dir a) => Q.proj u.val) e).trans tag))
    subst p
    exact ⟨j, e⟩
  obtain ⟨y, ey⟩ := locate Y 1 hb
  obtain ⟨w, ew⟩ := locate W 3 (by
    change Q.proj (A.add (D.dir b) (D.dir c)) = K.elem 3
    rw [Q.add_eq, hb, hc, K.plus]
    exact congrArg K.elem (by decide))
  have ynz : y ≠ 0 := fun e => avoid (by simpa only [e] using congrArg Subtype.val ey)
  obtain ⟨yw, hy⟩ := unmarked M 1 y
    (fun h => False.elim ((by decide : (1 : Fin 4) ≠ 0) h)) (fun _ => ynz)
    (fun h => False.elim ((by decide : (1 : Fin 4) ≠ 2) h))
  obtain ⟨ww, hw⟩ := unmarked M 3 w
    (fun h => False.elim ((by decide : (3 : Fin 4) ≠ 0) h))
    (fun h => False.elim ((by decide : (3 : Fin 4) ≠ 1) h))
    (fun h => False.elim ((by decide : (3 : Fin 4) ≠ 2) h))
  let i : Fin L.d := ⟨0, by omega⟩
  let j : Fin L.d := ⟨1, by omega⟩
  have layerZero (z : Labels O) : C.point (i, z) = (C.cols z).val := A.add_zero _
  have layerOne (z : Labels O) : C.point (j, z) = A.add (C.cols z).val (D.dir a) :=
    congrArg (A.add (C.cols z).val) (A.zero_add _)
  have atA : C.point (i, M.col (1, y)) = q.a :=
    (layerZero _).trans ((congrArg Subtype.val ey).trans ll.symm)
  have atB : C.point (i, M.col (3, w)) = q.b :=
    (layerZero _).trans ((congrArg Subtype.val ew).trans lr.symm)
  have atC : C.point (j, M.col (3, w)) = q.c :=
    (layerOne _).trans
      ((congrArg (fun z : HLabel A S (D.dir a) => A.add z.val (D.dir a)) ew).trans ur.symm)
  have atD : C.point (j, M.col (1, y)) = q.d :=
    (layerOne _).trans
      ((congrArg (fun z : HLabel A S (D.dir a) => A.add z.val (D.dir a)) ey).trans ul.symm)
  have off (x : Fin A.order) (h : Corner q x) : ∃ m o, x = C.point (m, .off o) := by
    rcases h with h | h | h | h
    · exact ⟨i, yw, (h.trans atA.symm).trans (congrArg (fun z => C.point (i, z)) hy)⟩
    · exact ⟨i, ww, (h.trans atB.symm).trans (congrArg (fun z => C.point (i, z)) hw)⟩
    · exact ⟨j, ww, (h.trans atC.symm).trans (congrArg (fun z => C.point (j, z)) hw)⟩
    · exact ⟨j, yw, (h.trans atD.symm).trans (congrArg (fun z => C.point (j, z)) hy)⟩
  have hW := (fourth_index M i 3 w).mpr rfl
  have hY : ¬ fourth M (index (j, M.col (1, y))) :=
    fun e => (by decide : (1 : Fin 4) ≠ 3) ((fourth_index M j 1 y).mp e)
  refine ⟨q, red, blue, ⟨fun {_} B => protect q off B,
    ⟨(i, M.col (3, w)), (j, M.col (1, y)), atB, atD, ?_, ?_⟩⟩⟩
  · exact fun e => hY (((boundary_components M hd hs hsl _ _).mp e).mp hW)
  · intro v
    by_cases h : fourth M v
    · exact .inl ((boundary_components M hd hs hsl _ _).mpr ⟨fun _ => h, fun _ => hW⟩)
    · exact .inr ((boundary_components M hd hs hsl _ _).mpr
        ⟨fun p => False.elim (hY p), fun p => False.elim (h p)⟩)

theorem decomp_of_placed_strip (hd : 2 ≤ L.d) (q : Square (LayerFactors D ab ac bc L))
    (V : VerticalFinish D ab ac bc L C q)
    {qs : List (Square (LayerFactors D ab ac bc L))} (B : StripList C q.blue qs)
    (apart : qs.Pairwise Apart) (red : Finish (reservedSquare q qs apart (V.free B)))
    (horizontal : ∀ k, k ≠ q.red → k ≠ q.blue →
      HorizontalPlan (LayerFactors D ab ac bc L) k qs ∧
      ∀ x y, Walk (Links (LayerFactors D ab ac bc L) k qs) x y) : HasThreeHamiltonDecomp A S :=
  strip_and_finish_to_decomp q B apart (V.free B) hd (fun () => rfl) (.inr V.pieces) red horizontal

end FinishSquare

end AlspachSixReg.ZeroInv.Klein
