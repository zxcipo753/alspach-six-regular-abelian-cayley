import AlspachSixReg.SpecGate
import AlspachSixReg.TwistedBundle
import AlspachSixReg.NoncyclicZeroInv
import AlspachSixReg.CirculantsAndThreeSheet

/-
The exact export section4_doubled_triangle remains unproved. Line 450 of
the manuscript invokes both cases of the three-sheet switching lemma.
The imports supply the cut residues and gaps. The module below gives the
reduction to the two missing decomposition cases.

For a concrete instance, take A = C18 × C3, a = (1,0), b = (1,1), c = 2b.
The direction indices are 3, 3, 6. Deleting the directions gives subgroup
orders 18, 54, 54. At c the large-index test fails because 2b = c.
The three plane labels in threeSquareLift cannot distinguish six cosets.

Lean was not run. Elaboration and warnings remain unverified.
-/

namespace AlspachSixReg
open SectionFour

variable {A : FinAbelianGroup} {S : SixRegCayley A}

private theorem dtMember {s x : Vertex A} :
    ZeroInv.CyclicMember A s x ↔ InDirection A s x := by
  constructor
  · intro hx
    induction hx with
    | zero => exact directionZero A s
    | generator => exact directionSelf A s
    | plus _ _ ih ik => exact directionAdd ih ik
    | minus _ ih => exact directionNeg ih
  · rintro ⟨p, q, rfl⟩
    have mul (n : Nat) : ZeroInv.CyclicMember A s (multiple A s n) := by
      induction n with
      | zero => exact .zero
      | succ n ih => exact .plus ih .generator
    exact .plus (mul p) (.minus (mul q))

private noncomputable def dtIndex (A : FinAbelianGroup) (s : Vertex A) :=
  (ZeroInv.quotient A s).B.order

private theorem dtIndexSpec (A : FinAbelianGroup) (s : Vertex A) :
    DirectionIndex A s (dtIndex A s) := by
  let Q := ZeroInv.quotient A s
  refine ⟨Q.proj, Q.onto, fun x y => (Q.same x y).trans ?_⟩
  constructor
  · rintro ⟨z, hz, e⟩
    exact ⟨z, dtMember.mp hz, e⟩
  · rintro ⟨z, hz, e⟩
    exact ⟨z, dtMember.mpr hz, e⟩

private noncomputable def dtPeriod (A : FinAbelianGroup) (s : Vertex A) :=
  Classical.choose (periodExists A s)

private theorem dtPeriodSpec (A : FinAbelianGroup) (s : Vertex A) :
    (0 < dtPeriod A s ∧ multiple A s (dtPeriod A s) = A.zero) ∧
    ∀ k, (0 < k ∧ multiple A s k = A.zero) → dtPeriod A s ≤ k :=
  Classical.choose_spec (periodExists A s)

private theorem dtPeriodDvd {s : Vertex A} {n : Nat}
    (e : multiple A s n = A.zero) : dtPeriod A s ∣ n := by
  obtain ⟨⟨hp, hz⟩, least⟩ := dtPeriodSpec A s
  have lt := Nat.mod_lt n hp
  have zero := (reduceMultiple hz n).trans e
  apply Nat.dvd_of_mod_eq_zero
  exact Classical.byContradiction fun hn =>
    (Nat.not_le_of_lt lt) (least (n % dtPeriod A s) ⟨Nat.pos_of_ne_zero hn, zero⟩)

private theorem dtCount (A : FinAbelianGroup) (s : Vertex A) :
    dtIndex A s * dtPeriod A s = A.order := by
  let h := dtIndex A s
  let m := dtPeriod A s
  obtain ⟨lab, onto, same⟩ := dtIndexSpec A s
  obtain ⟨⟨mp, mz⟩, least⟩ := dtPeriodSpec A s
  let rep (i : Fin h) := Classical.choose (onto i)
  have sec (i : Fin h) : lab (rep i) = i := Classical.choose_spec (onto i)
  let atPos (i : Fin h) (j : Fin m) := A.add (rep i) (multiple A s j.val)
  have label (i : Fin h) (j : Fin m) : lab (atPos i j) = i :=
    ((same (rep i) (atPos i j)).mpr
      ⟨_, directionMultiple (directionSelf A s) j.val, rfl⟩).symm.trans (sec i)
  let row (x : Fin (h * m)) : Fin h :=
    ⟨x.val / m, (Nat.div_lt_iff_lt_mul mp).mpr x.isLt⟩
  let col (x : Fin (h * m)) : Fin m := ⟨x.val % m, Nat.mod_lt _ mp⟩
  apply tbFinSize (fun x : Fin (h * m) => atPos (row x) (col x))
  constructor
  · intro x y e
    have er := (label (row x) (col x)).symm.trans
      ((congrArg lab e).trans (label (row y) (col y)))
    change A.add (rep (row x)) (multiple A s (col x).val) =
      A.add (rep (row y)) (multiple A s (col y).val) at e
    rw [er] at e
    have ec : col x = col y := multipleInjective least (A.add_left_cancel e)
    apply Fin.ext
    calc
      x.val = m * (row x).val + (col x).val := (Nat.div_add_mod _ _).symm
      _ = m * (row y).val + (col y).val := by rw [er, ec]
      _ = y.val := Nat.div_add_mod _ _
  · intro y
    let i := lab y
    obtain ⟨z, hz, hy⟩ := (same (rep i) y).mp (sec i)
    obtain ⟨j, ej⟩ := (directionRepresentatives mp mz z).mp hz
    have bound : j.val + i.val * m < h * m := calc
      j.val + i.val * m < m + i.val * m := Nat.add_lt_add_right j.isLt _
      _ = (i.val + 1) * m := by rw [Nat.succ_mul, Nat.add_comm]
      _ ≤ h * m := Nat.mul_le_mul_right m i.isLt
    let x : Fin (h * m) := ⟨j.val + i.val * m, bound⟩
    have er : row x = i := Fin.ext (by
      change (j.val + i.val * m) / m = i.val
      rw [Nat.add_mul_div_right _ _ mp, Nat.div_eq_of_lt j.isLt, Nat.zero_add])
    have ec : col x = j := Fin.ext (by
      change (j.val + i.val * m) % m = j.val
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt])
    refine ⟨x, ?_⟩
    change atPos (row x) (col x) = y
    rw [er, ec]
    exact (congrArg (A.add (rep i)) ej.symm).trans hy

private theorem dtOne {s : Vertex A} (h : dtIndex A s = 1) (x : Vertex A) :
    InDirection A s x := by
  have idx : DirectionIndex A s 1 := h ▸ dtIndexSpec A s
  obtain ⟨lab, _, same⟩ := idx
  exact cosetZero.mp ((same _ _).mp (Subsingleton.elim (lab A.zero) (lab x)))

private theorem dtThree {s : Vertex A} (hg : A.order = 3) (hs : s ≠ A.zero) :
    dtPeriod A s = 3 ∧ ∀ x, InDirection A s x := by
  obtain ⟨⟨hp, hz⟩, _⟩ := dtPeriodSpec A s
  have hn : dtPeriod A s ≠ 1 := by
    intro e
    rw [e] at hz
    exact hs (by simpa only [multiple, A.zero_add] using hz)
  have pos : 0 < dtIndex A s := (ZeroInv.quotient A s).B.order_pos
  have count := (dtCount A s).trans hg
  have one : dtIndex A s = 1 := by
    apply Classical.byContradiction
    intro h
    have big := Nat.mul_le_mul (show 2 ≤ dtIndex A s by omega)
      (show 2 ≤ dtPeriod A s by omega)
    omega
  rw [one, Nat.one_mul] at count
  exact ⟨count, dtOne one⟩

private theorem dtOutside {a s : Vertex A} (h : dtIndex A a = 3)
    (out : ¬ ZeroInv.CyclicMember A a s) :
    (∀ x, PairSpan A a s x) ∧ 3 ∣ dtPeriod A s := by
  let Q := ZeroInv.quotient A a
  let f : AddMap A Q.B := ⟨Q.proj, Q.add_eq⟩
  have nz : Q.proj s ≠ Q.B.zero := fun e => out ((Q.kernel s).mpr e)
  obtain ⟨three, all⟩ := dtThree (A := Q.B) h nz
  obtain ⟨⟨mp, mz⟩, _⟩ := dtPeriodSpec Q.B (Q.proj s)
  constructor
  · intro x
    obtain ⟨j, ej⟩ := (directionRepresentatives mp mz _).mp (all (Q.proj x))
    have he : Q.proj (multiple A s j.val) = Q.proj x :=
      (f.mapMultiple s j.val).trans ej.symm
    obtain ⟨z, hz, ex⟩ := (Q.same _ _).mp he
    exact ⟨z, _, dtMember.mp hz, directionMultiple (directionSelf A s) j.val,
      ex.symm.trans (A.add_comm _ _)⟩
  · rw [← three]
    apply dtPeriodDvd
    exact (f.mapMultiple s _).symm.trans
      ((congrArg Q.proj (dtPeriodSpec A s).1.2).trans Q.zero_eq)

private def dtTriple (D : ZeroInv.Directions A S) : Triple A S where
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
      · rw [e]
        exact D.named j
      · obtain ⟨r, er⟩ := D.named j
        obtain ⟨u, eu⟩ := S.gens_neg_closed r
        exact ⟨u, eu.symm.trans ((congrArg A.neg er).trans e.symm)⟩

private theorem dtAppend (D : ZeroInv.Directions A S) {u k : Fin 3} (ne : u ≠ k)
    {x y : Vertex A} (hx : ComplementMember A S (D.dir k) x)
    (hy : InDirection A (D.dir u) y) : ComplementMember A S (D.dir k) (A.add x y) := by
  obtain ⟨r, hr⟩ := D.named u
  have sep := D.distinct u k ne
  have walk (n : Nat) : ComplementMember A S (D.dir k) (A.add x (multiple A (D.dir u) n)) := by
    induction n with
    | zero => simpa only [multiple, A.add_zero] using hx
    | succ n ih =>
      have step := ComplementMember.step r ih (fun e => sep.1 (hr.symm.trans e))
        (fun e => sep.2 (hr.symm.trans e))
      simpa only [multiple, hr, A.add_assoc] using step
  obtain ⟨⟨mp, mz⟩, _⟩ := dtPeriodSpec A (D.dir u)
  obtain ⟨n, e⟩ := (directionRepresentatives mp mz y).mp hy
  exact e.symm ▸ walk n.val

private theorem dtComp (D : ZeroInv.Directions A S) {u v k : Fin 3}
    (uk : u ≠ k) (vk : v ≠ k) {x : Vertex A} (hx : PairSpan A (D.dir u) (D.dir v) x) :
    ComplementMember A S (D.dir k) x := by
  obtain ⟨y, z, hy, hz, rfl⟩ := hx
  have ey := dtAppend D uk (.zero : ComplementMember A S (D.dir k) A.zero) hy
  rw [A.zero_add] at ey
  exact dtAppend D vk ey hz

private theorem dtRest (D : ZeroInv.Directions A S) {i j k : Fin 3}
    (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k) {M : Vertex A → Prop}
    (mj : M (D.dir j)) (mk : M (D.dir k)) (neg : ∀ x, M x → M (A.neg x))
    (r : Fin 6) (hp : S.gens r ≠ D.dir i) (hn : S.gens r ≠ A.neg (D.dir i)) :
    M (S.gens r) := by
  have cases3 : ∀ a b c t : Fin 3, b ≠ a → c ≠ a → b ≠ c → t ≠ a → t = b ∨ t = c := by decide
  have both (d : Fin 3) (di : d ≠ i) : M (D.dir d) :=
    (cases3 i j k d ji ki jk di).elim (fun e => e.symm ▸ mj) (fun e => e.symm ▸ mk)
  obtain ⟨d, e | e⟩ := D.cover r
  · exact e.symm ▸ both d (fun h => hp (e.trans (congrArg D.dir h)))
  · exact e.symm ▸ neg _ (both d (fun h => hn (e.trans (congrArg (fun l => A.neg (D.dir l)) h))))

private theorem dtApart {s t : Vertex A} (C : CosetChart A s t) (h : 3 ≤ C.size) :
    ¬ InDirection A s (A.add t t) := by
  intro ht
  have hm : InDirection A s (multiple A t 2) := by simpa only [multiple, A.zero_add] using ht
  have he := congrArg Fin.val ((C.same A.zero (multiple A t 2)).mpr (cosetZero.mpr hm))
  rw [C.atZero, C.scalar, Nat.mod_eq_of_lt (show 2 < C.size by omega)] at he
  contradiction

private theorem dtOnto {n : Nat} (f : Fin n → Fin n) (hf : Function.Injective f)
    (y : Fin n) : ∃ x, f x = y := by
  apply Classical.byContradiction
  intro hn
  have nodup : (y :: (List.finRange n).map f).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,
      List.Pairwise.map f (fun _ _ h e => h (hf e)) (List.nodup_finRange n)⟩
    intro hmem
    obtain ⟨x, _, e⟩ := List.mem_map.mp hmem
    exact hn ⟨x, e⟩
  have sub : y :: (List.finRange n).map f ⊆ List.finRange n := fun _ _ => List.mem_finRange _
  have le := nodup.length_le_of_subset sub
  simp only [List.length_cons, List.length_map, List.length_finRange] at le
  omega

private theorem dtNested {b c : Vertex A} (lt : dtPeriod A c < dtPeriod A b)
    (hit : InDirection A c (A.add b b)) :
    dtPeriod A b = 2 * dtPeriod A c ∧ InDirection A b c := by
  let n := dtPeriod A c
  obtain ⟨⟨np, nz⟩, _⟩ := dtPeriodSpec A c
  have inside : InDirection A c (multiple A b 2) := by
    simpa only [multiple, A.zero_add] using hit
  obtain ⟨j, ej⟩ := (directionRepresentatives np nz _).mp inside
  have zero : multiple A b (2 * n) = A.zero := calc
    _ = multiple A (multiple A b 2) n := (multipleMul A b 2 n).symm
    _ = multiple A (multiple A c j.val) n := congrArg (fun x => multiple A x n) ej
    _ = multiple A (multiple A c n) j.val := by rw [multipleMul, multipleMul, Nat.mul_comm]
    _ = A.zero := by rw [show multiple A c n = A.zero from nz, multipleZero]
  have twice := (largeDivisorOfDouble np (Nat.le_of_lt lt) (dtPeriodDvd zero)).resolve_left
    (Nat.ne_of_gt lt)
  refine ⟨twice, ?_⟩
  have hitEven (u : Fin n) : ∃ k : Fin n, multiple A b (2 * u.val) = multiple A c k.val := by
    apply (directionRepresentatives np nz _).mp
    rw [← multipleMul A b 2 u.val]
    exact directionMultiple inside u.val
  let f (u : Fin n) := Classical.choose (hitEven u)
  have ef (u : Fin n) : multiple A b (2 * u.val) = multiple A c (f u).val :=
    Classical.choose_spec (hitEven u)
  let db (u : Fin n) : Fin (dtPeriod A b) := ⟨2 * u.val, by
    have hu : u.val < dtPeriod A c := u.isLt
    omega⟩
  have inj : Function.Injective f := by
    intro u v e
    have he := (ef u).trans ((congrArg (fun k : Fin n => multiple A c k.val) e).trans (ef v).symm)
    have ed : db u = db v := multipleInjective (dtPeriodSpec A b).2 he
    have ev := congrArg Fin.val ed
    change 2 * u.val = 2 * v.val at ev
    exact Fin.ext (by omega)
  obtain ⟨k, ek⟩ := (directionRepresentatives np nz c).mp (directionSelf A c)
  obtain ⟨u, eu⟩ := dtOnto f inj k
  have ec := ek.trans ((congrArg (fun l : Fin n => multiple A c l.val) eu.symm).trans (ef u).symm)
  exact ec.symm ▸ directionMultiple (directionSelf A b) (2 * u.val)

theorem section4_doubled_triangle_reduction (B : ClassicalInvFreeBaselines)
    (A : FinAbelianGroup) (S : SixRegCayley A) (D : ZeroInv.Directions A S)
    (i : Fin 3) (hdt : ZeroInv.DoubledTriangle D i) :
    HasThreeHamiltonDecomp A S ∨
    (¬ ∀ x, ComplementMember A S (D.dir i) x) ∧
    ∃ j k : Fin 3, ∃ h : Nat, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      DirectionIndex A (D.dir j) h ∧ 3 ≤ h ∧ 2 * h ≤ A.order / 3 ∧
      (DirectionIndex A (D.dir k) h ∨
        (DirectionIndex A (D.dir k) (2 * h) ∧ InDirection A (D.dir j) (D.dir k) ∧
          8 < A.order / h)) := by
  classical
  let a := D.dir i
  let I (r : Fin 3) := dtIndex A (D.dir r)
  have info (r : Fin 3) (ne : r ≠ i) := dtOutside (A := A) (a := a) (s := D.dir r) hdt.1 (hdt.2 r ne)
  obtain ⟨u, v, ui, vi, uv⟩ := (by decide :
    ∀ t : Fin 3, ∃ x y : Fin 3, x ≠ t ∧ y ≠ t ∧ x ≠ y) i
  have ordered : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ I j ≤ I k := by
    by_cases cmp : I u ≤ I v
    · exact ⟨u, v, ui, vi, uv, cmp⟩
    · exact ⟨v, u, vi, ui, uv.symm, by omega⟩
  obtain ⟨j, k, ji, ki, jk, order⟩ := ordered
  let b := D.dir j
  let c := D.dir k
  let h := I j
  let d := I k
  have ib : DirectionIndex A b h := dtIndexSpec A b
  have ic : DirectionIndex A c d := dtIndexSpec A c
  have restJ (x : Vertex A) : ComplementMember A S b x := dtComp D ji.symm jk.symm ((info k ki).1 x)
  have restK (x : Vertex A) : ComplementMember A S c x := dtComp D ki.symm jk ((info j ji).1 x)
  by_cases total : ∀ x, ComplementMember A S a x
  · apply Or.inl
    apply pairwiseHamiltonDecomposition B (dtTriple D)
    intro l x
    have cover : ∀ p q r t : Fin 3, q ≠ p → r ≠ p → q ≠ r → t = p ∨ t = q ∨ t = r := by decide
    rcases cover i j k l ji ki jk with e | e | e
    · exact e.symm ▸ total x
    · exact e.symm ▸ restJ x
    · exact e.symm ▸ restK x
  have free := (dtTriple D).free
  have regular : A.add a a ≠ A.zero := by
    obtain ⟨r, er⟩ := D.named i
    simpa only [er] using free r
  by_cases smallH : ∃ xs : Fin 16 → Vertex A, ∀ x, ComplementMember A S a x →
      ∃ t : Fin 16, xs t = x
  · exact Or.inl (B.smallQuarticFibre A S a (D.named i) regular smallH)
  by_cases doneH : HasThreeHamiltonDecomp A S
  · exact Or.inl doneH
  refine Or.inr ⟨total, j, k, h, ji, ki, jk, ib, ?_⟩
  have even : A.order % 2 = 0 := by
    have hn : A.order % 2 ≠ 1 := fun e => doneH (B.wlk09 A S free e)
    omega
  have hp : 0 < h := (ZeroInv.quotient A b).B.order_pos
  have atLeast : 3 ≤ h := by
    by_cases one : h = 1
    · exact False.elim (doneH (B.dean06 A S b free (D.named j) (dtOne one)))
    by_cases two : h = 2
    · exact False.elim (doneH (B.westlund12 A S b free (D.named j) (two ▸ ib) restJ))
    omega
  refine ⟨atLeast, ?_⟩
  have cb : h * dtPeriod A b = A.order := dtCount A b
  have cc : d * dtPeriod A c = A.order := dtCount A c
  have wide (large : 6 ≤ dtPeriod A b) : 2 * h ≤ A.order / 3 := by
    have le := Nat.mul_le_mul_left h large
    rw [cb] at le
    omega
  by_cases equal : d = h
  · have sameCount : d * dtPeriod A c = h * dtPeriod A b := cc.trans cb.symm
    rw [equal] at sameCount
    have len := Nat.eq_of_mul_eq_mul_left hp sameCount
    have large : 6 ≤ dtPeriod A b := by
      by_cases big : 6 ≤ dtPeriod A b
      · exact big
      obtain ⟨m, em⟩ := (info j ji).2
      change dtPeriod A b = 3 * m at em
      have pos := (dtPeriodSpec A b).1.1
      have three : dtPeriod A b = 3 := by omega
      exfalso
      apply doneH
      apply smallThreeByThreeComplement S B a b c (D.named i) regular
        (three ▸ (dtPeriodSpec A b).1.2) (len.trans three ▸ (dtPeriodSpec A c).1.2)
      intro r ep en
      refine dtRest D ji ki jk (M := PairSpan A b c) ?_ ?_ ?_ r ep en
      · exact ⟨b, A.zero, directionSelf A b, directionZero A c, (A.add_zero b).symm⟩
      · exact ⟨A.zero, c, directionZero A b, directionSelf A c, (A.zero_add c).symm⟩
      · rintro x ⟨y, z, hy, hz, rfl⟩
        exact ⟨A.neg y, A.neg z, directionNeg hy, directionNeg hz, A.neg_add y z⟩
    exact ⟨wide large, Or.inl (equal ▸ ic)⟩
  change h ≤ d at order
  have lt : h < d := by omega
  have short : dtPeriod A c < dtPeriod A b := by
    apply Nat.lt_of_not_ge
    intro le
    have wrong := Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right lt (dtPeriodSpec A b).1.1) (Nat.mul_le_mul_left d le)
    exact (Nat.ne_of_lt wrong) (cb.trans cc.symm)
  obtain ⟨C⟩ := cosetChartExists A c a (by
    intro x
    obtain ⟨y, z, hy, hz, e⟩ := (info k ki).1 x
    exact ⟨z, y, hz, hy, e.trans (A.add_comm _ _)⟩)
  have size := indexUnique C.index ic
  have hit : InDirection A c (A.add b b) := by
    apply Classical.byContradiction
    intro misses
    apply doneH
    apply B.westlund14 A S c d free even (D.named k) ic (by omega)
    rintro x ⟨r, rfl⟩ ep en
    refine dtRest D ki.symm jk ji.symm (M := fun x => ¬ InDirection A c (A.add x x))
      (dtApart C (by omega)) misses ?_ r ep en
    intro z hz hn
    apply hz
    simpa only [A.neg_add, A.neg_neg] using directionNeg hn
  obtain ⟨twice, contained⟩ := dtNested short hit
  have shape : d = 2 * h := Nat.eq_of_mul_eq_mul_right (dtPeriodSpec A c).1.1 (calc
    d * dtPeriod A c = h * dtPeriod A b := cc.trans cb.symm
    _ = (2 * h) * dtPeriod A c := by rw [twice, ← Nat.mul_assoc, Nat.mul_comm h 2])
  have huge : 16 < dtPeriod A b := by
    apply Nat.lt_of_not_ge
    intro small
    apply doneH
    apply smallCyclicComplement S B a b (D.named i) regular (dtPeriodSpec A b).1.1 small
      (dtPeriodSpec A b).1.2
    exact dtRest D ji ki jk (M := InDirection A b) (directionSelf A b) contained
      (fun _ hz => directionNeg hz)
  have divH : A.order / h = dtPeriod A b :=
    (congrArg (fun n => n / h) cb).symm.trans (Nat.mul_div_cancel_left _ hp)
  exact ⟨wide (by omega), Or.inr ⟨shape ▸ ic, contained, by rw [divH]; omega⟩⟩

end AlspachSixReg
