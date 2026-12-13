import AlspachSixReg.ZeroInvStripBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace AlspachSixReg

def ZeroInv.c4Add (i j : Fin 4) := i + j

namespace ZeroInvCyclic2Inside
open ZeroInv ZeroInv.Closure ZeroInv.StripBridge

/- Basic subgroup and period calculations, in the notation of the Klein case. -/
local instance (A : FinAbelianGroup) : Std.Associative A.add := ⟨A.add_assoc⟩
local instance (A : FinAbelianGroup) : Std.Commutative A.add := ⟨A.add_comm⟩

variable {A : FinAbelianGroup} {S : SixRegCayley A}

abbrev V (A : FinAbelianGroup) := Fin A.order
abbrev twice (A : FinAbelianGroup) (x : V A) := A.add x x

theorem exhaust (a b c i : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    i = a ∨ i = b ∨ i = c := by
  have h : ∀ a b c i : Fin 3, a ≠ b → a ≠ c → b ≠ c → i = a ∨ i = b ∨ i = c := by
    decide
  exact h a b c i ab ac bc

theorem cycCl (s : V A) : Closed A (CyclicMember A s) :=
  ⟨.zero, fun {_ _} h k => .plus h k, fun {_} h => .minus h⟩

theorem incl {P : V A → Prop} (H : Closed A P) {s x : V A}
    (hs : P s) (hx : CyclicMember A s x) : P x := by
  induction hx with
  | zero => exact H.zero
  | generator => exact hs
  | plus _ _ i j => exact H.plus i j
  | minus _ i => exact H.minus i

theorem diff {P : V A → Prop} (H : Closed A P) {x s y : V A}
    (hx : P x) (hy : P y) (e : A.add x s = y) : P s := by
  have h := H.plus (H.minus hx) hy
  rwa [← e, ← A.add_assoc, A.add_left_neg, A.zero_add] at h

theorem inMult (s : V A) (k : Nat) : CyclicMember A s (multiple A s k) :=
  (memberIffMultiple A s _).mpr ⟨k, rfl⟩

theorem hcl (S : SixRegCayley A) (s : V A) :
    Closed A (ComplementMember A S s) := by
  have plus {x y} (hx : ComplementMember A S s x) (hy : ComplementMember A S s y) :
      ComplementMember A S s (A.add x y) := by
    induction hy with
    | zero => simpa only [A.add_zero] using hx
    | step i _ p n ih =>
      rw [← A.add_assoc]
      exact .step i ih p n
  refine ⟨.zero, plus, ?_⟩
  intro x hx
  obtain ⟨k, e⟩ := (memberIffMultiple A x (A.neg x)).mp (.minus .generator)
  rw [← e]
  clear e
  induction k with
  | zero => exact .zero
  | succ k ih => exact plus ih hx

theorem horiz (D : Directions A S) {a b : Fin 3} (ba : b ≠ a) :
    ComplementMember A S (D.dir a) (D.dir b) := by
  obtain ⟨i, hi⟩ := D.named b
  obtain ⟨p, n⟩ := D.distinct b a ba
  simpa only [hi, A.zero_add] using
    (ComplementMember.step (A := A) (S := S) (c := D.dir a) i .zero
      (fun e => p (hi.symm.trans e)) (fun e => n (hi.symm.trans e)))

theorem splitEven {s x : V A} (h : CyclicMember A s x) :
    CyclicMember A (twice A s) x ∨
      ∃ u, CyclicMember A (twice A s) u ∧ A.add u s = x := by
  obtain ⟨k, rfl⟩ := (memberIffMultiple A s x).mp h
  clear h
  induction k with
  | zero => exact .inl .zero
  | succ k ih =>
    rcases ih with p | ⟨u, hu, eu⟩
    · exact .inr ⟨_, p, rfl⟩
    · change CyclicMember A _ (A.add (multiple A s k) s) ∨ _
      exact .inl (by rw [← eu, A.add_assoc]; exact .plus hu .generator)

theorem evenInside {P : V A → Prop} (H : Closed A P) {s x : V A}
    (hs : ¬ P s) (hd : P (twice A s)) (hx : P x) (h : CyclicMember A s x) :
    CyclicMember A (twice A s) x := by
  rcases splitEven h with e | ⟨u, hu, eu⟩
  · exact e
  · exact False.elim (hs (diff H (incl H hd hu) hx eu))

theorem spanTwo (D : Directions A S) {a b c : Fin 3}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {x : V A}
    (hx : ComplementMember A S (D.dir a) x) :
    ∃ u v, CyclicMember A (D.dir b) u ∧ CyclicMember A (D.dir c) v ∧ A.add u v = x := by
  let P (z : V A) := ∃ u v, CyclicMember A (D.dir b) u ∧
    CyclicMember A (D.dir c) v ∧ A.add u v = z
  have H : Closed A P := by
    constructor
    · exact ⟨_, _, .zero, .zero, A.zero_add _⟩
    · rintro _ _ ⟨u, v, hu, hv, rfl⟩ ⟨p, q, hp, hq, rfl⟩
      exact ⟨_, _, .plus hu hp, .plus hv hq, by ac_rfl⟩
    · rintro _ ⟨u, v, hu, hv, rfl⟩
      exact ⟨_, _, .minus hu, .minus hv, (A.neg_add _ _).symm⟩
  change P x
  have others (i : Fin 3) (hi : i ≠ a) : P (D.dir i) := by
    rcases exhaust a b c i ab ac bc with e | rfl | rfl
    · exact False.elim (hi e)
    · exact ⟨_, _, .generator, .zero, A.add_zero _⟩
    · exact ⟨_, _, .zero, .generator, A.zero_add _⟩
  induction hx with
  | zero => exact H.zero
  | step j _ p n ih =>
    apply H.plus ih
    obtain ⟨i, e | e⟩ := D.cover j
    · rw [e]
      exact others i (fun t => p (e.trans (congrArg D.dir t)))
    · rw [e]
      exact H.minus (others i (fun t => n (e.trans (congrArg (fun k => A.neg (D.dir k)) t))))

theorem twoValues {s x : V A} (hd : twice A s = A.zero)
    (h : CyclicMember A s x) : x = A.zero ∨ x = s := by
  have triv {u} (hu : CyclicMember A (twice A s) u) : u = A.zero := by
    rw [hd] at hu
    exact incl (P := fun v => v = A.zero)
      ⟨rfl, by rintro _ _ rfl rfl; exact A.zero_add _,
        by rintro _ rfl; exact A.neg_zero⟩ rfl hu
  rcases splitEven h with h | ⟨u, hu, e⟩
  · exact .inl (triv h)
  · rw [triv hu, A.zero_add] at e
    exact .inr e.symm

theorem multAdd (s : V A) (m n : Nat) :
    multiple A s (m+n) = A.add (multiple A s m) (multiple A s n) := by
  induction n with
  | zero => exact (A.add_zero _).symm
  | succ n ih => exact (congrArg (fun v => A.add v s) ih).trans (A.add_assoc _ _ _)

structure Period (t : V A) (r : Nat) : Prop where
  pos : 0 < r
  close : multiple A t r = A.zero
  reduce : ∀ k, multiple A t (k % r) = multiple A t k
  inj : Function.Injective (fun i : Fin r => multiple A t i.val)

theorem periodExists (t : V A) : ∃ r, Period (A := A) t r := by
  let v := multiple A t
  obtain ⟨n,en⟩ := (memberIffMultiple A t (A.neg t)).mp (.minus .generator)
  have candidate : 0 < n+1 ∧ v (n+1) = A.zero :=
    ⟨by omega, (congrArg (fun z => A.add z t) en).trans (A.add_left_neg t)⟩
  let P (k : Nat) := 0 < k ∧ v k = A.zero
  have least (N : Nat) : P N → ∃ r, P r ∧ ∀ k, P k → r ≤ k := by
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro h
      by_cases e : ∃ k, k < N ∧ P k
      · obtain ⟨k,hk,p⟩ := e
        exact ih k hk p
      · exact ⟨N,h,fun k p => Nat.le_of_not_lt (fun lt => e ⟨k,lt,p⟩)⟩
  obtain ⟨r,⟨hp,hz⟩,minimal⟩ := least (n+1) candidate
  have repeatBlock (i : Nat) : v (i+r) = v i := (multAdd (A := A) t i r).trans
    ((congrArg (A.add (v i)) hz).trans (A.add_zero _))
  have blocks (q i : Nat) : v (i+r*q) = v i := by
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, repeatBlock, ih]
  have separate (i j : Fin r) (lt : i.val < j.val) (e : v i.val = v j.val) : False := by
    have h : v (j.val-i.val) = A.zero := by
      apply A.add_left_cancel (x := v i.val)
      have f := multAdd (A := A) t i.val (j.val-i.val)
      change v (i.val+(j.val-i.val)) = A.add (v i.val) (v (j.val-i.val)) at f
      rw [← f, show i.val+(j.val-i.val) = j.val by omega, A.add_zero]
      exact e.symm
    have bad := minimal _ (show P (j.val-i.val) from ⟨by omega,h⟩)
    have bound := j.isLt
    omega
  refine ⟨r,hp,hz,fun k => ?_,fun {i j} e => ?_⟩
  · have h := blocks (k/r) (k%r)
    rw [Nat.mod_add_div] at h
    exact h.symm
  · have a : ¬ i.val < j.val := fun lt => separate i j lt e
    have b : ¬ j.val < i.val := fun lt => separate j i lt e.symm
    exact Fin.ext (by omega)

def sign (A : FinAbelianGroup) (e : Bool) (x : V A) :=
  if e then A.neg x else x

def signedDirs (D : Directions A S) (f : Fin 3 → V A)
    (hf : ∀ i, f i = D.dir i ∨ f i = A.neg (D.dir i)) : Directions A S where
  dir := f
  named := by
    intro i
    obtain ⟨j, e⟩ := D.named i
    rcases hf i with h | h
    · exact ⟨j, e.trans h.symm⟩
    · obtain ⟨l, g⟩ := S.gens_neg_closed j
      exact ⟨l, g.symm.trans ((congrArg A.neg e).trans h.symm)⟩
  distinct := by
    intro i j ne
    obtain ⟨p, n⟩ := D.distinct i j ne
    have ni := A.neg_neg (D.dir i)
    have nj := A.neg_neg (D.dir j)
    rcases hf i with h | h <;> rcases hf j with g | g <;> grind
  free := by
    intro i h
    obtain ⟨r, e⟩ := D.named i
    apply D.free i
    rcases hf i with g | g
    · exact g ▸ h
    · refine (A.isInvolution_iff_neg _).mpr ⟨e ▸ S.gens_ne_zero r, ?_⟩
      have eq := ((A.isInvolution_iff_neg _).mp h).2
      rw [g, A.neg_neg] at eq
      exact eq.symm
  cover := by
    intro r
    obtain ⟨i, m⟩ := D.cover r
    refine ⟨i, ?_⟩
    rcases hf i with h | h
    · rw [h]; exact m
    · rw [h, A.neg_neg]; exact m.symm

theorem noDouble (D : Directions A S) (i : Fin 3) :
    twice A (D.dir i) ≠ A.zero := by
  obtain ⟨j,e⟩ := D.named i
  exact fun h => D.free i ⟨e ▸ S.gens_ne_zero j, h⟩

theorem stepLong (s : V A) (h : twice A s ≠ A.zero) (x : V A) :
    A.add (A.add x s) s ≠ x := by
  intro e
  exact h (A.add_left_cancel ((A.add_assoc x s s).symm.trans (e.trans (A.add_zero x).symm)))

theorem swapped (D : Directions A S) {b c : Fin 3} (bc : b ≠ c) (o x y : V A) :
    (directionSquare D b c bc o).flip.edge c x y ↔
    (directionSquare D c b bc.symm o).flip.edge c x y := by
  let q := directionSquare D b c bc o
  let p := directionSquare D c b bc.symm o
  have corner : q.c = p.c := by
    change A.add (A.add o _) _ = A.add (A.add o _) _
    ac_rfl
  have hit : q.border x y ↔ p.border x y := by
    have ea : q.a = p.a := rfl
    have eb : q.b = p.d := rfl
    have ed : q.d = p.b := rfl
    unfold Square.border
    grind
  by_cases h : q.border x y
  · have e := q.onBorder (k := c) h
    have f := p.onBorder (k := c) (hit.mp h)
    change q.after c x y ↔ (initial D).edge (if c=b then c else if c=c then b else c) x y at e
    change p.after c x y ↔ (initial D).edge (if c=c then b else if c=b then c else c) x y at f
    simp only [ite_eq_right bc.symm] at e f
    exact e.trans f.symm
  · exact (q.offBorder h).trans (p.offBorder (fun t => h (hit.mpr t))).symm

abbrev Fact (A : FinAbelianGroup) (S : SixRegCayley A) := Factors (CayleyAdj A S.gens)
abbrev Band (A : FinAbelianGroup) := Nat → Fin 3 → V A → V A → Prop

section Board
variable {a : V A} (L : LayerChart A S a)

def atRow (_L : LayerChart A S a) (i : Nat) (x : V A) := layerVertex A a x i
def shift (L : LayerChart A S a) := multiple A a L.d

theorem level {x : V A} (hx : ComplementMember A S a x) {i : Nat} (hi : i < L.d) :
    (L.layer (atRow L i x)).val = i :=
  congrArg Fin.val (L.layer_embed ⟨x,hx⟩ ⟨i,hi⟩)

theorem placed {i j} {x y : V A} (hx : ComplementMember A S a x) (hy : ComplementMember A S a y) (hi : i < L.d) (hj : j < L.d)
    (e : atRow L i x = atRow L j y) : i = j ∧ x = y := by
  have eq := (level L hx hi).symm.trans ((congrArg (fun z => (L.layer z).val) e).trans (level L hy hj))
  subst j
  exact ⟨rfl, A.add_right_cancel e⟩

theorem advance (i : Nat) (x : V A) : A.add (atRow L i x) a = atRow L (i+1) x :=
  A.add_assoc _ _ _

theorem shift_in : ComplementMember A S a (shift L) := (L.mem_multiple _).mpr (Nat.dvd_refl _)

def Base (F : Fact A S) (k : Fin 3) (a : V A) :=
  ∀ x y, F.edge k x y ↔ directionEdge A a x y

theorem within {F : Fact A S} {k m} (base : Base F k a) (ne : m ≠ k)
    {x y} (h : F.edge m x y) : ComplementMember A S a x ↔ ComplementMember A S a y := by
  obtain ⟨i, hi⟩ := F.allowed h
  have e : S.gens i ≠ a := by
    intro e
    exact ne (F.unique h ((base x y).mpr (.inl (by rw [← e]; exact hi))))
  have n : S.gens i ≠ A.neg a := by
    intro n
    apply ne
    apply F.unique h
    apply (base x y).mpr
    right
    rw [← hi, n, A.add_assoc, A.add_left_neg, A.add_zero]
  exact ⟨fun t => hi ▸ ComplementMember.step i t e n, fun t => by
    have u : ComplementMember A S a (S.gens i) := by simpa only [A.zero_add] using
      (ComplementMember.step (A := A) (S := S) (c := a) i .zero e n)
    simpa only [← hi, A.add_assoc, A.add_right_neg, A.add_zero] using
      (hcl S a).plus t ((hcl S a).minus u)⟩

/-- Translate each independently coloured horizontal copy to its physical layer. -/
theorem stack (k : Fin 3) (R : Nat → Fact A S) (base : ∀ i, Base (R i) k a) :
    ∃ F : Fact A S, Base F k a ∧
      ∀ i, i < L.d → ∀ x y, ComplementMember A S a x → ∀ m,
        F.edge m (atRow L i x) (atRow L i y) ↔ (R i).edge m x y := by
  let n (x : V A) := (L.layer x).val
  let T (i : Nat) (x : V A) := A.add x (A.neg (multiple A a i))
  have back (i x) : T i (atRow L i x) = x := by
    simp only [T, atRow, layerVertex, A.add_assoc, A.add_right_neg, A.add_zero]
  have forth (i x) : atRow L i (T i x) = x := by
    simp only [T, atRow, layerVertex, A.add_assoc, A.add_left_neg, A.add_zero]
  have home (x) : ComplementMember A S a (T (n x) x) := by
    obtain ⟨⟨h,i⟩, rfl⟩ := L.bijective.2 x
    change ComplementMember A S a (T (n (atRow L i.val h.val)) (atRow L i.val h.val))
    rw [show n (atRow L i.val h.val) = i.val from level L h.property i.isLt, back]
    exact h.property
  let E (m : Fin 3) (x y : V A) := (R (n x)).edge m (T (n x) x) (T (n x) y)
  have vert : ∀ x y, E k x y ↔ directionEdge A a x y := by
    have side (i x y) : A.add (T i x) a = T i y ↔ A.add x a = y := by
      unfold T
      rw [show A.add (A.add x (A.neg (multiple A a i))) a =
        A.add (A.add x a) (A.neg (multiple A a i)) by ac_rfl]
      exact ⟨fun h => A.add_right_cancel h, fun h => by rw [h]⟩
    intro x y
    exact (base _ _ _).trans (or_congr (side _ _ _) (side _ _ _))
  have reg (m) : TwoRegular (E m) := by
    constructor
    · intro x y e
      by_cases mk : m = k
      · subst m; exact (vert y x).mpr (Or.symm ((vert x y).mp e))
      have hy := (within (base (n x)) mk e).mp (home x)
      have eq : n y = n x := by
        have z := level L hy (L.layer x).isLt
        change (L.layer (atRow L (n x) (T (n x) y))).val = _ at z
        rw [forth] at z
        exact z
      unfold E
      rw [eq]
      exact ((R (n x)).regular m).symm e
    · intro x; exact ((R (n x)).regular m).loopless (T (n x) x)
    · intro x
      obtain ⟨u,v,ne,h⟩ := ((R (n x)).regular m).degree (T (n x) x)
      refine ⟨atRow L (n x) u, atRow L (n x) v, fun e => ne (A.add_right_cancel e), fun y => ?_⟩
      have eq (z) : T (n x) y = z ↔ y = atRow L (n x) z :=
        ⟨fun e => (forth _ _).symm.trans (congrArg (atRow L (n x)) e),
         fun e => by rw [e, back]⟩
      exact (h _).trans (or_congr (eq u) (eq v))
  have adj (i x y) : CayleyAdj A S.gens (T i x) (T i y) ↔ CayleyAdj A S.gens x y := by
    have side (j : Fin 6) : A.add (T i x) (S.gens j) = T i y ↔ A.add x (S.gens j) = y := by
      unfold T
      rw [show A.add (A.add x (A.neg (multiple A a i))) (S.gens j) =
        A.add (A.add x (S.gens j)) (A.neg (multiple A a i)) by ac_rfl]
      exact ⟨fun h => A.add_right_cancel h, fun h => by rw [h]⟩
    constructor
    · rintro ⟨j,h⟩
      exact ⟨j,(side j).mp h⟩
    · rintro ⟨j,h⟩
      exact ⟨j,(side j).mpr h⟩
  let F : Fact A S := ⟨E, reg, fun {_ x y} h => (adj (n x) x y).mp ((R (n x)).allowed h),
    fun {x y} h => (R (n x)).cover ((adj (n x) x y).mpr h),
    fun {_ _ x _} h g => (R (n x)).unique h g⟩
  refine ⟨F, vert, fun i hi x y hx m => ?_⟩
  change E m _ _ ↔ _
  unfold E
  rw [show n (atRow L i x) = i from level L hx hi, back, back]

def touches (J : Band A) (i : Nat) (z : V A) :=
  ∃ m x y, J i m x y ∧ (z = x ∨ z = y)

structure Legal (k : Fin 3) (R : Nat → Fact A S) (J : Band A) : Prop where
  avail : ∀ {i m x y}, i+1 < L.d → J i m x y → m ≠ k ∧ ComplementMember A S a x ∧ ComplementMember A S a y ∧
    (R i).edge m x y ∧ (R (i+1)).edge m x y
  matching : ∀ {i m x y n u v}, i+1 < L.d → J i m x y → J i n u v →
    (x = u ∨ x = v ∨ y = u ∨ y = v) → m = n ∧ x = u ∧ y = v
  alternate : ∀ {i m x y n u v}, i+2 < L.d → J i m x y → J (i+1) n u v →
    ¬ SameUndirEdge x y u v

structure VerticalTest (J : Band A) (f : Nat → V A → Int) : Prop where
  wrap : ∀ x, ComplementMember A S a x → f (L.d-1) x = f 0 (A.add x (shift L))
  cap : ∀ {i m x y}, i+1 < L.d → J i m x y →
    f i x = f i y ∧ f (i+1) x = f (i+1) y
  free : ∀ {i x}, i+1 < L.d → ComplementMember A S a x → ¬ touches J i x → f i x = f (i+1) x

structure HorizontalTest (R : Nat → Fact A S) (J : Band A) (m : Fin 3)
    (f : Nat → V A → Int) : Prop where
  bridge : ∀ {i x y}, i+1 < L.d → J i m x y →
    f i x = f (i+1) x ∧ f i y = f (i+1) y
  rest : ∀ {i x y}, i < L.d → ComplementMember A S a x → (R i).edge m x y →
    (∀ j u v, j+1 < L.d → (i = j ∨ i = j+1) → J j m u v →
      SameUndirEdge x y u v → False) → f i x = f i y

def Uniform (f : Nat → V A → Int) : Prop :=
  ∀ i, i < L.d → ∀ x, ComplementMember A S a x → f i x = f 0 A.zero


/-- Reserve one face per selected lower left corner. -/
theorem reserve {F : Fact A S} (P : Square F → Prop)
    (apart : ∀ p q, P p → P q → p.a = q.a → p = q)
    (sep : ∀ p q, P p → P q → p.a ≠ q.a → Apart p q) :
    ∃ qs : List (Square F), qs.Pairwise Apart ∧ ∀ p, p ∈ qs ↔ P p := by
  classical
  have build (xs : List (V A)) :
      ∃ qs : List (Square F), qs.Pairwise Apart ∧ ∀ p, p ∈ qs ↔ P p ∧ p.a ∈ xs := by
    induction xs with
    | nil => exact ⟨[], .nil, by simp⟩
    | cons x xs ih =>
      obtain ⟨qs,h,mem⟩ := ih
      by_cases add : ∃ p, P p ∧ p.a = x ∧ x ∉ xs
      · obtain ⟨p,hp,rfl,no⟩ := add
        refine ⟨p::qs, List.pairwise_cons.mpr ⟨?_,h⟩, fun q => ?_⟩
        · intro q m
          obtain ⟨hq,mq⟩ := (mem q).mp m
          exact sep p q hp hq (fun e => no (e.symm ▸ mq))
        · rw [List.mem_cons, mem, List.mem_cons]
          constructor
          · rintro (rfl | ⟨u,v⟩)
            · exact ⟨hp,.inl rfl⟩
            · exact ⟨u,.inr v⟩
          · rintro ⟨u,e | e⟩
            · exact .inl (apart q p u hp e)
            · exact .inr ⟨u,e⟩
      · refine ⟨qs,h,fun p => ?_⟩
        rw [mem, List.mem_cons]
        exact ⟨fun h => ⟨h.1,.inr h.2⟩, fun h => ⟨h.1,h.2.elim
          (fun e => Classical.byContradiction (fun ne => add ⟨p,h.1,e,by rw [← e]; exact ne⟩)) id⟩⟩
  obtain ⟨qs,h,m⟩ := build (List.finRange A.order)
  exact ⟨qs,h,fun p => (m p).trans ⟨And.left,fun t => ⟨t,List.mem_finRange _⟩⟩⟩

theorem complete {k : Fin 3} {R : Nat → Fact A S} {J : Band A}
    (hd : 2 ≤ L.d) (base : ∀ i, Base (R i) k a) (legal : Legal L k R J)
    (vert : ∀ f, VerticalTest L J f → Uniform L f)
    (horizTest : ∀ m, m ≠ k → ∀ f, HorizontalTest L R J m f → Uniform L f) :
    HasThreeHamiltonDecomp A S := by
  classical
  obtain ⟨F,B,row⟩ := stack L k R base
  let pt := atRow L
  let face {i m x y} (hi : i+1 < L.d) (h : J i m x y) : Square F :=
    let a₁ := legal.avail hi h
    columnSquare (A := A) (S := S) (F := F) m k a₁.1 (pt i x) (pt i y)
      (pt (i+1) x) (pt (i+1) y)
      ((row i (by omega) x y a₁.2.1 m).mpr a₁.2.2.2.1)
      ((row _ hi x y a₁.2.1 m).mpr a₁.2.2.2.2)
      ((B _ _).mpr (.inl (advance L _ _))) ((B _ _).mpr (.inl (advance L _ _)))
  let P (q : Square F) := ∃ i m x y, ∃ hi : i+1 < L.d, ∃ h : J i m x y, q = face hi h
  have up {i m x y} (hi : i+1 < L.d) (h : J i m x y) {z w} (br : (face hi h).border z w)
      (e : F.edge k z w) : (z = pt i x ∨ z = pt i y) ∧ w = A.add z a ∨
        (w = pt i x ∨ w = pt i y) ∧ z = A.add w a := by
    let q := face hi h
    have l : A.add q.a a = q.d := advance L _ _
    have r : A.add q.b a = q.c := advance L _ _
    have n : ¬ F.edge k q.a q.b := fun g => q.different (F.unique q.ab g)
    have o : ¬ F.edge k q.c q.d := fun g => q.different (F.unique q.cd g)
    have e' := (F.regular _).symm e
    change q.border z w at br
    change (z = q.a ∨ z = q.b) ∧ _ ∨ (w = q.a ∨ w = q.b) ∧ _
    unfold Square.border at br
    grind
  have long (z) : A.add (A.add z a) a ≠ z := by
    intro e
    obtain ⟨u,v,ne,deg⟩ := (F.regular k).degree z
    have one {w} (h : F.edge k z w) : A.add z a = w :=
      ((B _ _).mp h).elim id (fun t => A.add_right_cancel (e.trans t.symm))
    exact ne ((one ((deg u).mpr (.inl rfl))).symm.trans (one ((deg v).mpr (.inr rfl))))
  have tail {i m x y} (hi : i+1 < L.d) (h : J i m x y) {z}
      (br : (face hi h).border z (A.add z a)) : z = pt i x ∨ z = pt i y :=
    (up hi h br ((B _ _).mpr (.inl rfl))).elim And.left (fun e => False.elim (long z e.2.symm))
  have rail {i m x y} (hi : i+1 < L.d) (h : J i m x y) {z w}
      (br : (face hi h).border z w) (e : ¬ F.edge k z w) :
      SameUndirEdge z w (pt i x) (pt i y) ∨ SameUndirEdge z w (pt (i+1) x) (pt (i+1) y) := by
    let q := face hi h
    have g : F.edge k q.b q.c := q.bc
    have l : F.edge k q.d q.a := q.da
    have g' := (F.regular _).symm g
    have l' := (F.regular _).symm l
    change q.border z w at br
    change SameUndirEdge z w q.a q.b ∨ SameUndirEdge z w q.d q.c
    unfold Square.border at br
    unfold SameUndirEdge
    grind
  have same {i m x y j n u v} (hi : i+1 < L.d) (h : J i m x y)
      (hj : j+1 < L.d) (g : J j n u v)
      (eq : pt i x = pt j u ∨ pt i x = pt j v ∨ pt i y = pt j u ∨ pt i y = pt j v) :
      face hi h = face hj g := by
    obtain ⟨_,hx,hy,_⟩ := legal.avail hi h
    obtain ⟨_,hu,hv,_⟩ := legal.avail hj g
    have t : i = j ∧ (x = u ∨ x = v ∨ y = u ∨ y = v) := by
      rcases eq with e | e | e | e
      · obtain ⟨s,t⟩ := placed L hx hu (by omega) (by omega) e; exact ⟨s,.inl t⟩
      · obtain ⟨s,t⟩ := placed L hx hv (by omega) (by omega) e; exact ⟨s,.inr (.inl t)⟩
      · obtain ⟨s,t⟩ := placed L hy hu (by omega) (by omega) e; exact ⟨s,.inr (.inr (.inl t))⟩
      · obtain ⟨s,t⟩ := placed L hy hv (by omega) (by omega) e; exact ⟨s,.inr (.inr (.inr t))⟩
    obtain ⟨rfl,t⟩ := t
    obtain ⟨rfl,rfl,rfl⟩ := legal.matching hi h g t
    rfl
  have unrail {i j x y u v} (hi : i < L.d) (hj : j < L.d)
      (hx : ComplementMember A S a x) (hy : ComplementMember A S a y) (hu : ComplementMember A S a u) (hv : ComplementMember A S a v)
      (e : SameUndirEdge (pt i x) (pt i y) (pt j u) (pt j v)) :
      i = j ∧ SameUndirEdge x y u v := by
    rcases e with ⟨e,f⟩ | ⟨e,f⟩
    · obtain ⟨rfl,rfl⟩ := placed L hx hu hi hj e
      exact ⟨rfl,.inl ⟨rfl,A.add_right_cancel f⟩⟩
    · obtain ⟨rfl,rfl⟩ := placed L hx hv hi hj e
      exact ⟨rfl,.inr ⟨rfl,A.add_right_cancel f⟩⟩
  have hit {p q} (hp : P p) (hq : P q) {z w} (ep : p.border z w) (eq : q.border z w) : p = q := by
    obtain ⟨i,m,x,y,hi,h,rfl⟩ := hp
    obtain ⟨j,n,u,v,hj,g,rfl⟩ := hq
    by_cases e : F.edge k z w
    · have a₀ := up hi h ep e
      have a₁ := up hj g eq e
      have l₀ := long z
      apply same hi h hj g
      grind
    obtain ⟨_,hx,hy,_⟩ := legal.avail hi h
    obtain ⟨_,hu,hv,_⟩ := legal.avail hj g
    have pick : ∃ s t, (s=i ∨ s=i+1) ∧ (t=j ∨ t=j+1) ∧
        SameUndirEdge (pt s x) (pt s y) (pt t u) (pt t v) := by
      rcases rail hi h ep e with l | l <;> rcases rail hj g eq e with r | r
      · exact ⟨i,j,.inl rfl,.inl rfl,by unfold SameUndirEdge at l r ⊢; grind⟩
      · exact ⟨i,j+1,.inl rfl,.inr rfl,by unfold SameUndirEdge at l r ⊢; grind⟩
      · exact ⟨i+1,j,.inr rfl,.inl rfl,by unfold SameUndirEdge at l r ⊢; grind⟩
      · exact ⟨i+1,j+1,.inr rfl,.inr rfl,by unfold SameUndirEdge at l r ⊢; grind⟩
    obtain ⟨s,t,hs,ht,he⟩ := pick
    obtain ⟨st,uv⟩ := unrail (by omega) (by omega) hx hy hu hv he
    rcases (show i=j ∨ i+1=j ∨ j+1=i by omega) with rfl | rfl | rfl
    · apply same hi h hj g
      unfold SameUndirEdge at uv
      grind
    · exact False.elim (legal.alternate hj h g uv)
    · exact False.elim (legal.alternate hi g h (SameUndirEdge.comm uv))
  obtain ⟨qs,apart,mem⟩ := reserve P (by
    rintro _ _ ⟨i,m,x,y,hi,h,rfl⟩ ⟨j,n,u,v,hj,g,rfl⟩ e
    exact same hi h hj g (.inl e)) (by
      intro p q hp hq ne z w l r
      exact ne (congrArg Square.a (hit hp hq l r)))
  let G := switchList F qs apart
  have bars {i m x y} (hi : i+1 < L.d) (h : J i m x y) :
      (G.edge m (pt i x) (pt (i+1) x) ∧ G.edge m (pt i y) (pt (i+1) y)) ∧
      (G.edge k (pt i x) (pt i y) ∧ G.edge k (pt (i+1) x) (pt (i+1) y)) := by
    let q := face hi h
    have mq : q ∈ qs := (mem q).mpr ⟨i,m,x,y,hi,h,rfl⟩
    have give {z w} (br : q.border z w) (e : F.edge k z w) : G.edge m z w :=
      (switchList_onBorder apart mq br m).mpr (q.transfer br e)
    have take {z w} (br : q.border z w) (e : F.edge m z w) : G.edge k z w := by
      apply (switchList_onBorder apart mq br k).mpr
      have t := q.onBorder (k := k) br
      change q.flip.edge k z w ↔ F.edge (if k=m then k else if k=k then m else k) z w at t
      rw [ite_eq_right (legal.avail hi h).1.symm, ite_eq_left rfl] at t
      exact t.mpr e
    exact ⟨⟨give (Or.inl ⟨.inl rfl,.inr rfl⟩) ((F.regular _).symm q.da),
      give (Or.inr ⟨.inr rfl,.inl rfl⟩) q.bc⟩,
      take (Or.inl ⟨.inl rfl,.inl rfl⟩) q.ab,
      take (Or.inr ⟨.inr rfl,.inr rfl⟩) ((F.regular _).symm q.cd)⟩
  apply G.toDecomp A.order_pos
  intro m u v
  let val (z) : Int := if Walk (G.edge m) u z then 1 else 0
  have step {x y} (e : G.edge m x y) : val x = val y := by
    have t : Walk (G.edge m) u x ↔ Walk (G.edge m) u y :=
      ⟨fun p => .join p (.edge e),fun p => .join p (.back (.edge e))⟩
    simp only [val,t]
  let f i x := val (pt i x)
  have uniform : Uniform L f := by
    by_cases mk : m=k
    · subst m
      apply vert
      have keep {i x} (hi : i < L.d) (hx : ComplementMember A S a x)
          (off : ∀ j, j+1 < L.d → i=j → ¬ touches J j x) :
          f i x = f (i+1) x := by
        apply step (x := pt i x) (y := pt (i+1) x)
        rw [show pt (i+1) x = A.add (pt i x) a from (advance L _ _).symm]
        refine (switchList_offBorder apart ?_ k).mpr ((B _ _).mpr (.inl rfl))
        intro q mq br
        obtain ⟨j,n,z,w,hj,g,rfl⟩ := (mem q).mp mq
        obtain ⟨_,hz,hw,_⟩ := legal.avail hj g
        rcases tail hj g br with e | e
        · obtain ⟨ij,xz⟩ := placed L hx hz hi (by omega) e
          exact off j hj ij ⟨n,z,w,g,.inl xz⟩
        · obtain ⟨ij,xw⟩ := placed L hx hw hi (by omega) e
          exact off j hj ij ⟨n,z,w,g,.inr xw⟩
      constructor
      · intro x hx
        have t := keep (i := L.d-1) (by omega) hx (fun _ _ _ => by omega)
        rw [show L.d-1+1=L.d by omega] at t
        exact t.trans (congrArg val (A.add_zero _).symm)
      · intro i n x y hi h
        exact ⟨step (bars hi h).2.1,step (bars hi h).2.2⟩
      · intro i x hi hx no
        exact keep (by omega) hx (by rintro _ _ rfl; exact no)
    · apply horizTest m mk
      constructor
      · intro i x y hi h
        exact ⟨step (bars hi h).1.1,step (bars hi h).1.2⟩
      · intro i x y hi hx e no
        have hy := (within (base i) mk e).mp hx
        have old := (row i hi x y hx m).mpr e
        apply step (x := pt i x) (y := pt i y)
        refine (switchList_offBorder apart ?_ m).mpr old
        intro q mq br
        obtain ⟨j,n,z,w,hj,g,rfl⟩ := (mem q).mp mq
        obtain ⟨_,hz,hw,_⟩ := legal.avail hj g
        have single {l} (hl : l < L.d) (eq : l=j ∨ l=j+1)
            (edge : F.edge n (pt l z) (pt l w))
            (he : SameUndirEdge (pt i x) (pt i y) (pt l z) (pt l w)) : False := by
          obtain ⟨rfl,uv⟩ := unrail hi hl hx hy hz hw he
          have mn : m=n := by
            apply F.unique old
            rcases uv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · exact edge
            · exact (F.regular _).symm edge
          subst n
          exact no j z w hj eq g uv
        rcases rail hj g br (fun t => mk (F.unique old t)) with l | l
        · exact single (by omega) (.inl rfl) (face hj g).ab l
        · exact single hj (.inr rfl) ((F.regular _).symm (face hj g).cd) l
  have allV (z : V A) : val z = f 0 A.zero := by
    obtain ⟨⟨x,i⟩,rfl⟩ := L.bijective.2 z
    exact uniform i.val i.isLt x.val x.property
  have eq := (allV u).trans (allV v).symm
  by_cases p : Walk (G.edge m) u v
  · exact p
  · have start : Walk (G.edge m) u u := .stay _
    simp [val,start,p] at eq
end Board


section Rows
variable {a : V A} {L : LayerChart A S a} {R : Nat → Fact A S}
  {J : Band A} {m k : Fin 3} {f : Nat → V A → Int}

def Flat (E : V A → V A → Prop) (g : V A → Int) :=
  ∀ x y, ComplementMember A S a x → E x y → g x = g y

theorem follow {F : Fact A S} {g : V A → Int} (B : Base F k a) (mk : m ≠ k)
    (h : Flat (a := a) (S := S) (F.edge m) g) {x y}
    (w : Walk (F.edge m) x y) (hx : ComplementMember A S a x) : g x = g y := by
  have go {u v} (p : Walk (F.edge m) u v) : (ComplementMember A S a u ↔ ComplementMember A S a v) ∧ (ComplementMember A S a u → g u = g v) := by
    induction p with
    | stay => exact ⟨Iff.rfl,fun _ => rfl⟩
    | edge e => exact ⟨within B mk e,fun t => h _ _ t e⟩
    | back _ ih => exact ⟨ih.1.symm,fun t => (ih.2 (ih.1.mpr t)).symm⟩
    | join _ _ i j => exact ⟨i.1.trans j.1,fun t => (i.2 t).trans (j.2 (i.1.mp t))⟩
  exact (go w).2 hx

theorem bypass {F : Fact A S} {g : V A → Int} (B : Base F k a) (mk : m ≠ k)
    {x y} (hx : ComplementMember A S a x) (e : F.edge m x y)
    (h : ∀ u v, ComplementMember A S a u → Walk (F.edge m) x u → F.edge m u v →
      ¬ SameUndirEdge u v x y → g u = g v) : g x = g y := by
  let E u v := F.edge m u v ∧ ¬ SameUndirEdge u v x y
  have go {u v} (p : Walk E u v) :
      Walk (F.edge m) u v ∧ (ComplementMember A S a u ↔ ComplementMember A S a v) ∧ (ComplementMember A S a u → Walk (F.edge m) x u → g u = g v) := by
    induction p with
    | stay => exact ⟨.stay _,Iff.rfl,fun _ _ => rfl⟩
    | edge t => exact ⟨.edge t.1,within B mk t.1,fun s w => h _ _ s w t.1 t.2⟩
    | back _ i => exact ⟨.back i.1,i.2.1.symm,fun s w =>
        (i.2.2 (i.2.1.mpr s) (.join w (.back i.1))).symm⟩
    | join _ _ i j => exact ⟨.join i.1 j.1,i.2.1.trans j.2.1,fun s w =>
        (i.2.2 s w).trans (j.2.2 (i.2.1.mp s) (.join w i.1))⟩
  exact (go (detour (F.regular _) e)).2.2 hx (.stay _)

def Restored (J : Band A) (m : Fin 3) (f : Nat → V A → Int) (j : Nat) :=
  ∀ {x y}, J j m x y → f j x = f j y

theorem recovered (T : HorizontalTest L R J m f) {j i x y}
    (hi : j+1 < L.d) (ij : i=j ∨ i=j+1) (g : J j m x y) :
    f i x = f i y ↔ f j x = f j y := by
  rcases ij with rfl | rfl
  · exact Iff.rfl
  · rw [← (T.bridge hi g).1, ← (T.bridge hi g).2]

theorem uncut (T : HorizontalTest L R J m f) {i x y} (hi : i < L.d) (hx : ComplementMember A S a x)
    (e : (R i).edge m x y)
    (h : ∀ j u v, j+1 < L.d → (i=j ∨ i=j+1) → J j m u v →
      SameUndirEdge x y u v → f j u = f j v) : f i x = f i y := by
  classical
  by_cases eq : f i x = f i y
  · exact eq
  apply T.rest hi hx e
  intro j u v hj ij g s
  have r := (recovered T hj ij g).mpr (h j u v hj ij g s)
  rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact eq r
  · exact eq r.symm

def Single (J : Band A) (m : Fin 3) (i : Nat) :=
  ∀ {x y u v}, J i m x y → J i m u v → x = u ∧ y = v

theorem peel (B : ∀ i, Base (R i) k a) (D : Legal L k R J) (mk : m ≠ k)
    (T : HorizontalTest L R J m f) (one : ∀ i, 0 < i → Single J m i)
    {j} (hj : j+1 < L.d) (single : Single J m j) : Restored J m f j := by
  have go (n i : Nat) (bound : L.d ≤ i+2+n) (hi : i+1 < L.d) (s : Single J m i) :
      Restored J m f i := by
    induction n generalizing i with
    | zero =>
      intro x y g
      apply (recovered T hi (Or.inr rfl) g).mp
      obtain ⟨_,hx,_,_,e⟩ := D.avail hi g
      apply bypass (B _) mk hx e
      intro u v hu _ uv ne
      apply T.rest hi hu uv
      intro l p q hl il h r
      obtain rfl : l=i := by omega
      obtain ⟨rfl,rfl⟩ := s g h
      exact ne r
    | succ n ih =>
      intro x y g
      apply (recovered T hi (Or.inr rfl) g).mp
      obtain ⟨_,hx,_,_,e⟩ := D.avail hi g
      apply bypass (B _) mk hx e
      intro u v hu _ uv ne
      apply uncut T hi hu uv
      intro l p q hl il h r
      rcases il with eq | eq
      · exact ih l (by omega) hl (one l (by omega)) h
      · obtain rfl : l=i := by omega
        obtain ⟨rfl,rfl⟩ := s g h
        exact False.elim (ne r)
  intro x y g
  exact go L.d j (by omega) hj single g

def Spans (F : Fact A S) (m : Fin 3) (a : V A) :=
  ∀ x y, ComplementMember A S a x → ComplementMember A S a y → Walk (F.edge m) x y

theorem across (B : ∀ i, Base (R i) k a) (D : Legal L k R J) (mk : m ≠ k)
    (T : HorizontalTest L R J m f) (allCuts : ∀ j, j+1 < L.d → Restored J m f j)
    (sp : ∀ i, i < L.d → Spans (R i) m a)
    (has : ∀ i, i+1 < L.d → ∃ x y, J i m x y) : Uniform L f := by
  have flat (i) (hi : i < L.d) : Flat (S := S) (a := a) ((R i).edge m) (f i) :=
    fun _ _ hx e => uncut T hi hx e (fun j _ _ hj _ g _ => allCuts j hj g)
  have eq (i) (hi : i < L.d) (x) (hx : ComplementMember A S a x) : f i x = f i A.zero :=
    follow (B i) mk (flat i hi) (sp i hi x _ hx .zero) hx
  intro i hi x hx
  refine (eq i hi x hx).trans ?_
  clear hx x
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨u,v,g⟩ := has i hi
    have h := (D.avail hi g).2.1
    exact (eq _ hi u h).symm.trans ((T.bridge hi g).1.symm.trans
      ((eq i (by omega) u h).trans (ih (by omega))))

theorem simpleRows (B : ∀ i, Base (R i) k a) (D : Legal L k R J) (mk : m ≠ k)
    (T : HorizontalTest L R J m f) (sp : ∀ i, i < L.d → Spans (R i) m a)
    (one : ∀ i, Single J m i) (has : ∀ i, i+1 < L.d → ∃ x y, J i m x y) :
    Uniform L f :=
  across B D mk T (fun j hj => peel B D mk T (fun i _ => one i) hj (one j)) sp has

end Rows

section Paint
variable (D : Directions A S) {a b c : Fin 3}

noncomputable abbrev faceAt (bc : b ≠ c) (o : V A) := (directionSquare D b c bc o).flip

theorem paintBase (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (o : V A) :
    Base (faceAt D bc o) a (D.dir a) :=
  (directionSquare D b c bc o).otherColour ab ac

theorem original (bc : b ≠ c) {o x y} (step : A.add x (D.dir b) = y)
    (h : x ≠ o ∧ x ≠ A.add o (D.dir c)) : (faceAt D bc o).edge b x y := by
  subst y
  let q := directionSquare D b c bc o
  have old : (initial D).edge b x (A.add x (D.dir b)) := .inl rfl
  refine (q.offBorder (k := b) ?_).mpr old
  intro hit
  have n : ¬ (initial D).edge c x (A.add x (D.dir b)) := fun e => bc ((initial D).unique old e)
  have t : A.add q.a (D.dir b) = q.b := rfl
  have z : A.add q.d (D.dir b) = q.c := by
    change A.add (A.add o _) _ = A.add (A.add o _) _; ac_rfl
  have n₁ := stepLong (A := A) _ (noDouble D b) q.a
  have n₂ := stepLong (A := A) _ (noDouble D b) q.d
  have l : (initial D).edge c q.b q.c := q.bc
  have l' := ((initial D).regular _).symm l
  have r : (initial D).edge c q.d q.a := q.da
  have r' := ((initial D).regular _).symm r
  change x ≠ q.a ∧ x ≠ q.d at h
  unfold Square.border at hit
  grind

theorem other (bc : b ≠ c) {o x y} (step : A.add x (D.dir c) = y)
    (h : x ≠ o ∧ x ≠ A.add o (D.dir b)) : (faceAt D bc o).edge c x y :=
  (swapped D bc _ _ _).mpr (original D bc.symm step h)

theorem moved (bc : b ≠ c) {o x y} (step : A.add x (D.dir c) = y)
    (h : x = o ∨ x = A.add o (D.dir b)) : (faceAt D bc o).edge b x y := by
  let q := directionSquare D b c bc o
  subst y
  rcases h with rfl | rfl
  · exact q.transfer (Or.inl ⟨.inl rfl,.inr rfl⟩) (((initial D).regular _).symm q.da)
  · exact q.transfer (Or.inr ⟨.inr rfl,.inl rfl⟩) q.bc

theorem splitH (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (cross : CyclicMember A (D.dir b) (twice A (D.dir c))) {o x}
    (ho : ComplementMember A S (D.dir a) o) (hx : ComplementMember A S (D.dir a) x) :
    ∃ h, CyclicMember A (D.dir b) h ∧
      (A.add o h = x ∨ A.add (A.add o (D.dir c)) h = x) := by
  obtain ⟨u,v,hu,hv,ev⟩ := spanTwo D ab ac bc ((hcl S _).plus ((hcl S _).minus ho) hx)
  have eh : A.add o (A.add (A.neg o) x) = x := by rw [← A.add_assoc,A.add_right_neg,A.zero_add]
  rcases splitEven hv with hv | ⟨w,hw,ew⟩
  · exact ⟨_, .plus hu (incl (cycCl (A := A) _) cross hv), .inl (by rw [ev]; exact eh)⟩
  · refine ⟨A.add u w, .plus hu (incl (cycCl (A := A) _) cross hw), .inr ?_⟩
    rw [← ev, ← ew] at eh
    exact Eq.trans (by ac_rfl) eh

theorem painted (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {o}
    (ho : ComplementMember A S (D.dir a) o)
    (cross : CyclicMember A (D.dir b) (twice A (D.dir c))) :
    Spans (faceAt D bc o) b (D.dir a) :=
  fun _ _ hx hy => squareConnectsTwoCosets D bc _ _ _
    (splitH D ab ac bc cross ho hx) (splitH D ab ac bc cross ho hy)

theorem paintedOther (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {o}
    (ho : ComplementMember A S (D.dir a) o)
    (cross : CyclicMember A (D.dir c) (twice A (D.dir b))) :
    Spans (faceAt D bc o) c (D.dir a) := by
  intro x y hx hy
  exact mapWalk id (fun {_ _} e => .edge ((swapped D bc o _ _).mpr e))
    (painted D ac ab bc.symm ho cross x y hx hy)

theorem whole (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (inside : CyclicMember A (D.dir b) (D.dir c)) {x}
    (hx : ComplementMember A S (D.dir a) x) : CyclicMember A (D.dir b) x := by
  obtain ⟨u,v,hu,hv,rfl⟩ := spanTwo D ab ac bc hx
  exact .plus hu (incl (cycCl (A := A) _) inside hv)

theorem plain (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (inside : CyclicMember A (D.dir b) (D.dir c)) :
    Spans (initial D) b (D.dir a) := by
  intro x y hx hy
  exact (directionWalk _ _ _).mpr ⟨_,.plus (.minus (whole D ab ac bc inside hx))
    (whole D ab ac bc inside hy),by rw [← A.add_assoc,A.add_right_neg,A.zero_add]⟩
end Paint


section Ends

theorem interval {T : Type} (f : Nat → T) {s t : Nat} (st : s ≤ t)
    (go : ∀ n, s ≤ n → n < t → f n = f (n + 1)) : f s = f t := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := by omega
    rfl
  | succ t ih =>
    by_cases e : s = t + 1
    · rw [e]
    · exact (ih (by omega) (fun n hn ht => go n hn (by omega))).trans (go t (by omega) (by omega))

variable {a : V A} {L : LayerChart A S a} {J : Band A} {f : Nat → V A → Int}

def endpoint {X : Type} (u v : X) (i : Nat) := if i%2=0 then u else v
def lane {X : Type} (u m v : X) (i : Nat) (x y : X) :=
  x = endpoint u v i ∧ y = m

def Strand (L : LayerChart A S a) (J : Band A) (f : Nat → V A → Int)
    (u v : V A) (P : V A → Prop) : Prop :=
  ComplementMember A S a u ∧ ComplementMember A S a v ∧ P u ∧ P v ∧
  (∀ i, 0 < i → i+1 < L.d → ∀ x, P x → f i x = f i v) ∧
  (∀ i, 0 < i → i+1 < L.d → ¬ touches J i (endpoint v u i))

theorem laneStrand (T : VerticalTest L J f) {u m v k}
    (hu : ComplementMember A S a u) (hv : ComplementMember A S a v) (edges : ∀ i, J i k (endpoint u v i) m)
    (free : ∀ i, 0 < i → i+1 < L.d → ¬ touches J i (endpoint v u i)) :
    Strand L J f u v (fun z => z=u ∨ z=m ∨ z=v) := by
  refine ⟨hu,hv,.inl rfl,.inr (.inr rfl),?_,free⟩
  intro i lo hi x hx
  have one := (T.cap hi (edges i)).1
  have two := (T.cap (i := i-1) (by omega) (edges (i-1))).2
  rw [show i-1+1=i by omega] at two
  unfold endpoint at one two
  split at one <;> split at two <;> first | omega | grind

theorem crossing (hd : 2 ≤ L.d) (T : VerticalTest L J f) {u v P}
    (s : Strand L J f u v P) :
    f 1 v = f (L.d-1) (endpoint v u L.d) ∧
    ∀ i, 0 < i → i+1 < L.d → ∀ x, P x → f i x = f 1 v := by
  obtain ⟨hu,hv,pu,pv,mid,free⟩ := s
  have eq (i) (lo : 0 < i) (hi : i+1 < L.d) : f 1 v = f i v := by
    apply interval (fun n => f n v) lo
    intro j lj hj
    have h := free j lj (by omega)
    unfold endpoint at h
    split at h
    · exact T.free (by omega) hv h
    · exact (mid j lj (by omega) u pu).symm.trans
        ((T.free (by omega) hu h).trans (mid (j+1) (by omega) (by omega) u pu))
  refine ⟨?_,fun i lo hi x hx => (mid i lo hi x hx).trans (eq i lo hi).symm⟩
  by_cases two : L.d=2
  · rw [two] <;> rfl
  let j := L.d-2
  have lo : 0 < j := by dsimp [j]; omega
  have hi : j+1 < L.d := by dsimp [j]; omega
  have en : endpoint v u L.d = endpoint v u j := by
    unfold endpoint
    rw [show L.d%2=j%2 by dsimp [j]; omega]
  rw [en,show L.d-1=j+1 by dsimp [j]; omega]
  have member : P (endpoint v u j) := by unfold endpoint; split; exact pv; exact pu
  have home : ComplementMember A S a (endpoint v u j) := by unfold endpoint; split; exact hv; exact hu
  exact (eq j lo hi).trans ((mid j lo hi _ member).symm.trans (T.free hi home (free j lo hi)))

theorem along (hd : 2 ≤ L.d) (T : VerticalTest L J f) {u v P}
    (s : Strand L J f u v P) (no : ¬ touches J 0 v) :
    f 0 v = f 0 (A.add (endpoint v u L.d) (shift L)) :=
  (T.free (by omega) s.2.1 no).trans ((crossing hd T s).1.trans
    (T.wrap _ (by unfold endpoint; split <;> first | exact s.2.1 | exact s.1)))

def Reached (L : LayerChart A S a) (J : Band A) (f : Nat → V A → Int) (x : V A) :=
  (∃ u v P, Strand L J f u v P ∧ P x) ∨
  (∀ i, 0 < i → i+1 < L.d → ¬ touches J i x)

theorem reachEnd {x : V A} (hd : 2 ≤ L.d) (T : VerticalTest L J f) (hx : ComplementMember A S a x)
    (h : Reached L J f x) {i} (lo : 0 < i) (hi : i+1 < L.d) :
    ∃ y, ComplementMember A S a y ∧ f i x = f (L.d-1) y := by
  rcases h with ⟨u,v,P,s,p⟩ | free
  · have t := crossing hd T s
    exact ⟨endpoint v u L.d,by unfold endpoint; split <;> first | exact s.2.1 | exact s.1,
      (t.2 i lo hi x p).trans t.1⟩
  · exact ⟨x,hx,interval (fun j => f j x) (by omega)
      (fun j l r => T.free (by omega) hx (free j (by omega) (by omega)))⟩

theorem upper (hd : 2 ≤ L.d) (T : VerticalTest L J f) (even : L.d%2=0)
    {x} (hx : ComplementMember A S a x)
    (hit : (∃ u P, Strand L J f u x P) ∨ (∀ i, 0<i → i+1<L.d → ¬ touches J i x)) :
    f 1 x = f 0 (A.add x (shift L)) := by
  refine Eq.trans ?_ (T.wrap x hx)
  rcases hit with ⟨u,P,s⟩ | off
  · simpa only [endpoint,ite_eq_left even] using (crossing hd T s).1
  · exact interval (fun i => f i x) (by omega)
      (fun i l r => T.free (by omega) hx (off i l (by omega)))

theorem straight (_hd : 2 ≤ L.d) (T : VerticalTest L J f) {x} (hx : ComplementMember A S a x)
    (no : ∀ i, i+1<L.d → ¬ touches J i x) :
    f 0 x = f 0 (A.add x (shift L)) :=
  (interval (fun i => f i x) (show 0 ≤ L.d-1 by omega)
    (fun i _ r => T.free (by omega) hx (no i (by omega)))).trans (T.wrap x hx)

theorem ends (hd : 2 ≤ L.d) (T : VerticalTest L J f)
    (coverage : ∀ x, Reached L J f x)
    (bottom : ∀ x, ComplementMember A S a x → f 0 x = f 0 A.zero) : Uniform L f := by
  have top (x) (hx : ComplementMember A S a x) := (T.wrap x hx).trans (bottom _ ((hcl S a).plus hx (shift_in L)))
  intro i hi x hx
  by_cases lo : i=0
  · subst i; exact bottom _ hx
  by_cases high : i=L.d-1
  · subst i; exact top x hx
  obtain ⟨y,hy,e⟩ := reachEnd hd T hx (coverage x) (i := i) (by omega) (by omega)
  exact e.trans (top y hy)

theorem lastCap (hd : 2 ≤ L.d) (T : VerticalTest L J f) {m x y}
    (hx : ComplementMember A S a x) (hy : ComplementMember A S a y) (h : J (L.d-2) m x y) :
    f 0 (A.add x (shift L)) = f 0 (A.add y (shift L)) := by
  have t := (T.cap (by omega) h).2
  rw [show L.d-2+1=L.d-1 by omega] at t
  exact (T.wrap _ hx).symm.trans (t.trans (T.wrap _ hy))

end Ends


section Algebra
variable {a b c x y t : V A} {r : Nat}

theorem sub (h : CyclicMember A x y) (p : CyclicMember A y t) : CyclicMember A x t :=
  incl (cycCl (A := A) x) h p

theorem dbl (x : V A) : CyclicMember A x (twice A x) := .plus .generator .generator

theorem sub2 (h : CyclicMember A x y) : CyclicMember A (twice A x) (twice A y) := by
  induction h with
  | zero =>
    change CyclicMember A (twice A x) (A.add A.zero A.zero)
    rw [A.zero_add]
    exact .zero
  | generator => exact .generator
  | @plus u v _ _ i j =>
    rw [show twice A (A.add u v) = A.add (twice A u) (twice A v) by unfold twice; ac_rfl]
    exact .plus i j
  | @minus u _ i =>
    change CyclicMember A (twice A x) (A.add (A.neg u) (A.neg u))
    rw [← A.neg_add]
    exact .minus i

theorem half {z} (h : CyclicMember A (twice A a) z) :
    ∃ u, CyclicMember A a u ∧ twice A u = z := by
  induction h with
  | zero => exact ⟨_,.zero,A.zero_add _⟩
  | generator => exact ⟨_,.generator,rfl⟩
  | plus _ _ i j =>
    obtain ⟨u,hu,rfl⟩ := i
    obtain ⟨v,hv,rfl⟩ := j
    exact ⟨_,.plus hu hv,by unfold twice; ac_rfl⟩
  | minus _ i =>
    obtain ⟨u,hu,rfl⟩ := i
    exact ⟨_,.minus hu,(A.neg_add _ _).symm⟩

def Pair (A : FinAbelianGroup) (a b : V A) :=
  ∀ P, Closed A P → P a → P b → ∀ x, P x

theorem noncyclic (nc : ¬ CyclicGroup A) (gen : Pair A a b) :
    ¬ CyclicMember A b a := fun h => nc ⟨b,gen _ (cycCl (A := A) b) h .generator⟩

theorem evenRel (nc : ¬ CyclicGroup A) (gen : Pair A a b)
    (h : CyclicMember A a (twice A b)) : CyclicMember A (twice A a) (twice A b) := by
  rcases splitEven h with ha | ⟨v,hv,e⟩
  · exact ha
  obtain ⟨u,hu,rfl⟩ := half hv
  let z := A.add b (A.neg u)
  have za : twice A z = a := by
    calc
      _ = A.add (twice A b) (A.neg (twice A u)) := by
        unfold z twice
        rw [A.neg_add]
        ac_rfl
      _ = a := by rw [← e,A.add_comm (twice A u),A.add_assoc,A.add_right_neg,A.add_zero]
  have az : CyclicMember A z a := za ▸ dbl (A := A) z
  have bz : CyclicMember A z b := by
    have h' := CyclicMember.plus (CyclicMember.generator (A := A) (s := z)) (sub az hu)
    simpa only [z,A.add_assoc,A.add_left_neg,A.add_zero] using h'
  exact False.elim (nc ⟨z, gen _ (cycCl (A := A) z) az bz⟩)

theorem evenGen (nc : ¬ CyclicGroup A) (gen : Pair A a b)
    (h : CyclicMember A a (twice A b)) : ¬ CyclicMember A (twice A a) a := by
  intro e
  have d := evenRel nc gen h
  obtain ⟨u,hu,eq⟩ := half (CyclicMember.plus d e)
  let z := A.add u (A.neg b)
  have za : twice A z = a := by
    calc
      _ = A.add (twice A u) (A.neg (twice A b)) := by
        unfold z twice
        rw [A.neg_add]
        ac_rfl
      _ = a := by rw [eq,A.add_comm (twice A b),A.add_assoc,A.add_right_neg,A.add_zero]
  have az : CyclicMember A z a := za ▸ dbl (A := A) z
  have bz : CyclicMember A z b := by
    have h' := CyclicMember.plus (CyclicMember.minus
      (CyclicMember.generator (A := A) (s := z))) (sub az hu)
    rw [show A.add (A.neg z) u = b by
      unfold z; rw [A.neg_add,A.neg_neg,A.add_comm (A.neg u),A.add_assoc,A.add_left_neg,A.add_zero]] at h'
    exact h'
  exact nc ⟨z,gen _ (cycCl (A := A) z) az bz⟩

theorem twoSheet (idx : (quotient A a).B.order = 2) (out : ¬ CyclicMember A a b) :
    ∀ x, CyclicMember A a x ∨ ∃ y, CyclicMember A a y ∧ A.add b y = x := by
  let Q := quotient A a
  have ne : Q.proj b ≠ Q.B.zero := fun e => out ((Q.kernel _).mpr e)
  intro x
  have p : Q.proj x = Q.B.zero ∨ Q.proj x = Q.proj b := by
    change Q.B.order = 2 at idx
    omega
  exact p.imp (Q.kernel _).mpr (fun e => (Q.same _ _).mp e.symm)

theorem genTwo (idx : (quotient A a).B.order = 2) (out : ¬ CyclicMember A a b) :
    Pair A a b := by
  intro P cl ha hb x
  rcases twoSheet idx out x with h | ⟨y,hy,rfl⟩
  · exact incl cl ha h
  · exact cl.plus hb (incl cl ha hy)

theorem doubleIn (idx : (quotient A a).B.order = 2) (b : V A) :
    CyclicMember A a (twice A b) := by
  by_cases p : CyclicMember A a b
  · exact .plus p p
  rcases twoSheet idx p (twice A b) with h | ⟨y,hy,eq⟩
  · exact h
  · have yb : y = b := A.add_left_cancel eq
    exact False.elim (p (yb ▸ hy))

theorem indexOfPair (nc : ¬ CyclicGroup A) (gen : Pair A a b)
    (h : CyclicMember A b (twice A a)) : (quotient A b).B.order = 2 := by
  let R := quotient A b
  have nz : R.proj a ≠ R.B.zero := fun e => noncyclic nc gen ((R.kernel _).mpr e)
  let f (k : Fin 2) := if k = 0 then R.B.zero else R.proj a
  have d : twice R.B (R.proj a) = R.B.zero :=
    (R.add_eq _ _).symm.trans ((R.kernel _).mp h)
  let P x := CyclicMember R.B (R.proj a) (R.proj x)
  have cl : Closed A P := by
    constructor
    · unfold P; rw [R.zero_eq]; exact .zero
    · intro x y hx hy; unfold P; rw [R.add_eq]; exact .plus hx hy
    · intro x hx; unfold P; rw [R.neg_eq]; exact .minus hx
  have pb : P b := by unfold P; rw [(R.kernel b).mp .generator]; exact .zero
  apply Eq.symm
  apply tbFinSize f
  constructor
  · intro p q e
    have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases two p with rfl | rfl <;> rcases two q with rfl | rfl
    · rfl
    · exact False.elim (nz e.symm)
    · exact False.elim (nz e)
    · rfl
  · intro v
    obtain ⟨x,rfl⟩ := R.onto v
    rcases twoValues d (gen P cl .generator pb x) with e | e
    · exact ⟨0,e.symm⟩
    · exact ⟨1,e.symm⟩

theorem modIn (P : Period (A := A) t r) {i j : Nat} (hi : i < r) (hj : j < r)
    (h : multiple A t i = multiple A t j) : i = j :=
  congrArg Fin.val (show (⟨i,hi⟩ : Fin r) = ⟨j,hj⟩ from P.inj h)

theorem repIn (P : Period (A := A) t r) (h : CyclicMember A t x) :
    ∃ i, i < r ∧ multiple A t i = x := by
  obtain ⟨i,hi⟩ := (memberIffMultiple A t x).mp h
  exact ⟨i%r,Nat.mod_lt _ P.pos,(P.reduce i).trans hi⟩

theorem line (o t : V A) (i : Nat) :
    A.add (A.add o (multiple A t i)) t = A.add o (multiple A t (i+1)) := A.add_assoc _ _ _

theorem closeLine (P : Period (A := A) t r) (o : V A) :
    A.add o (multiple A t r) = A.add o (multiple A t 0) := by rw [P.close] <;> rfl

theorem doubleEven (x : V A) (k : Nat) :
    CyclicMember A (twice A x) (multiple A x (2*k)) := by
  induction k with
  | zero => exact .zero
  | succ k ih =>
    rw [Nat.mul_succ,multAdd]
    exact .plus ih (by simpa only [multiple,A.zero_add] using
      (CyclicMember.generator (A := A) (s := twice A x)))

theorem evenOf (n : ¬ CyclicMember A (twice A x) x) {k : Nat}
    (h : CyclicMember A (twice A x) (multiple A x k)) : k%2=0 := by
  by_cases e : k%2=0
  · exact e
  rw [show k=2*(k/2)+1 by omega] at h
  exact False.elim (n (diff (cycCl (A := A) _) (doubleEven (A := A) x (k/2)) h rfl))

theorem bothValues {D : Directions A S} {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (cont : ∀ s, ∃ l, l ≠ s ∧ CyclicMember A (D.dir s) (twice A (D.dir l))) :
    CyclicMember A (D.dir i) (twice A (D.dir j)) ∨ CyclicMember A (D.dir i) (twice A (D.dir k)) := by
  obtain ⟨l,n,h⟩ := cont i
  rcases exhaust i j k l ij ik jk with e | e | e
  · exact False.elim (n e)
  · exact .inl (e ▸ h)
  · exact .inr (e ▸ h)

theorem chooseSigns (D : Directions A S) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (e g : Bool) :
    ∃ E : Directions A S, E.dir i=D.dir i ∧ E.dir j=sign A e (D.dir j) ∧
      E.dir k=sign A g (D.dir k) := by
  let f (l : Fin 3) :=
    if l=j then sign A e (D.dir j) else if l=k then sign A g (D.dir k) else D.dir l
  have choice (l : Fin 3) : f l=D.dir l ∨ f l=A.neg (D.dir l) := by
    by_cases lj : l=j
    · subst l
      cases e <;> simp [f,sign]
    · by_cases lk : l=k
      · subst l
        cases g <;> simp [f,sign,jk.symm]
      · exact .inl (by simp [f,lj,lk])
  exact ⟨signedDirs D f choice,by change f i=_; simp [f,ij,ik],
    by change f j=_; simp [f],by change f k=_; simp [f,jk.symm]⟩

theorem signIn (A : FinAbelianGroup) (e : Bool) (x : V A) :
    CyclicMember A x (sign A e x) ∧ CyclicMember A (sign A e x) x := by
  cases e with
  | false => exact ⟨.generator,.generator⟩
  | true =>
    refine ⟨.minus .generator,?_⟩
    change CyclicMember A (A.neg x) x
    simpa only [A.neg_neg] using (CyclicMember.minus (CyclicMember.generator (A := A) (s := A.neg x)))

end Algebra


section PairStrips
variable {a : V A} {L : LayerChart A S a} {R : Nat → Fact A S} {k b c : Fin 3}
  {u m v w n z g e : V A} {finish : Prop} {f : Nat → V A → Int}

def duo (A : FinAbelianGroup) (b c : Fin 3) (u m v w n z : V A)
    (finish : Prop) (g e : V A) : Band A :=
  fun i j x y => (j=b ∧ lane u m v i x y) ∨ (j=c ∧ lane w n z i x y) ∨
    (finish ∧ i=0 ∧ j=b ∧ x=g ∧ y=e)

def Clear (u m w n g e : V A) :=
  g ≠ e ∧ g ≠ u ∧ g ≠ m ∧ g ≠ w ∧ g ≠ n ∧ e ≠ u ∧ e ≠ m ∧ e ≠ w ∧ e ≠ n


theorem duoLegal (bk : b ≠ k) (ck : c ≠ k)
    (dis : [u,m,v,w,n,z].Nodup) (clear : finish → Clear (A := A) u m w n g e)
    (mem : ComplementMember A S a u ∧ ComplementMember A S a m ∧ ComplementMember A S a v ∧ ComplementMember A S a w ∧ ComplementMember A S a n ∧ ComplementMember A S a z)
    (first : ∀ i, i<L.d → (R i).edge b u m ∧ (0<i → (R i).edge b v m))
    (second : ∀ i, i<L.d → (R i).edge c w n ∧ (0<i → (R i).edge c z n))
    (fin : finish → ComplementMember A S a g ∧ ComplementMember A S a e ∧ (R 0).edge b g e ∧ (R 1).edge b g e) :
    Legal L k R (duo A b c u m v w n z finish g e) := by
  simp at dis
  unfold Clear at clear
  obtain ⟨hu,hm,hv,hw,hn,hz⟩ := mem
  constructor
  · intro i j x y hi h
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨a₁,rfl,rfl,rfl,rfl⟩
    · have l := first i (by omega)
      have r := first (i+1) hi
      unfold endpoint
      split
      · exact ⟨bk,hu,hm,l.1,r.1⟩
      · exact ⟨bk,hv,hm,l.2 (by omega),r.2 (by omega)⟩
    · have l := second i (by omega)
      have r := second (i+1) hi
      unfold endpoint
      split
      · exact ⟨ck,hw,hn,l.1,r.1⟩
      · exact ⟨ck,hz,hn,l.2 (by omega),r.2 (by omega)⟩
    · exact ⟨bk,fin a₁⟩
  · intro i j x y l p q _ h t eq
    unfold duo lane endpoint at h t
    grind
  · intro i j x y l p q _ h t eq
    unfold duo lane endpoint at h t
    unfold SameUndirEdge at eq
    have parity : (i%2=0 ↔ (i+1)%2≠0) := by omega
    grind

theorem duoStrands (T : VerticalTest L (duo A b c u m v w n z finish g e) f)
    (dis : [u,m,v,w,n,z].Nodup) (mem : ComplementMember A S a u ∧ ComplementMember A S a v ∧ ComplementMember A S a w ∧ ComplementMember A S a z) :
    Strand L (duo A b c u m v w n z finish g e) f u v (fun x => x=u ∨ x=m ∨ x=v) ∧
    Strand L (duo A b c u m v w n z finish g e) f w z (fun x => x=w ∨ x=n ∨ x=z) ∧
    (∀ x, Reached L (duo A b c u m v w n z finish g e) f x) ∧
    (∀ x, x≠u → x≠m → x≠w → x≠n → ComplementMember A S a x → L.d%2=0 →
      f 1 x = f 0 (A.add x (shift L))) := by
  simp at dis
  have off (x) (p : ¬ (x=u ∨ x=m ∨ x=v)) (q : ¬ (x=w ∨ x=n ∨ x=z)) :
      ∀ i, 0<i → i+1<L.d → ¬ touches (duo A b c u m v w n z finish g e) i x := by
    rintro i hi _ ⟨j,y,t,h,r⟩
    unfold duo lane endpoint at h
    grind
  have s := laneStrand T (m := m) (k := b) mem.1 mem.2.1
    (fun _ => .inl ⟨rfl,rfl,rfl⟩) (by
      rintro i hi _ ⟨j,y,t,h,r⟩
      unfold duo lane endpoint at h
      unfold endpoint at r
      grind)
  have t := laneStrand T (m := n) (k := c) mem.2.2.1 mem.2.2.2
    (fun _ => .inr (.inl ⟨rfl,rfl,rfl⟩)) (by
      rintro i hi _ ⟨j,y,t,h,r⟩
      unfold duo lane endpoint at h
      unfold endpoint at r
      grind)
  refine ⟨s,t,fun x => ?_,fun x xu xm xw xn hx ev => ?_⟩
  · by_cases p : x=u ∨ x=m ∨ x=v
    · exact .inl ⟨_,_,_,s,p⟩
    by_cases q : x=w ∨ x=n ∨ x=z
    · exact .inl ⟨_,_,_,t,q⟩
    exact .inr (off x p q)
  · have pos := L.positive
    apply upper (by omega) T ev hx
    by_cases a₁ : x=v
    · subst x; exact .inl ⟨_,_,s⟩
    by_cases a₂ : x=z
    · subst x; exact .inl ⟨_,_,t⟩
    exact .inr (off x (by grind) (by grind))

theorem duoEven (hd : 2 ≤ L.d) (ev : L.d%2=0) (T : VerticalTest L (duo A b c u m v w n z finish g e) f)
    (dis : [u,m,v,w,n,z].Nodup) (clear : finish → Clear (A := A) u m w n g e)
    (mem : ComplementMember A S a u ∧ ComplementMember A S a m ∧ ComplementMember A S a v ∧ ComplementMember A S a w ∧ ComplementMember A S a n ∧ ComplementMember A S a z) (fin : finish → ComplementMember A S a g ∧ ComplementMember A S a e)
    (bottom : ∀ F : V A → Int,
      F u = F m → F w = F n → (finish → F g = F e) →
      F (A.add u (shift L)) = F (A.add m (shift L)) →
      F (A.add w (shift L)) = F (A.add n (shift L)) →
      (finish → F (A.add g (shift L)) = F (A.add e (shift L))) →
      (∀ x, ComplementMember A S a x → x≠u → x≠m → x≠w → x≠n → (finish → x≠g ∧ x≠e) →
        F x = F (A.add x (shift L))) → ∀ x, ComplementMember A S a x → F x = F A.zero) :
    Uniform L f := by
  obtain ⟨hu,hm,hv,hw,hn,hz⟩ := mem
  obtain ⟨_,_,cover,up⟩ := duoStrands T dis ⟨hu,hv,hw,hz⟩
  have last : (L.d-2)%2=0 := by omega
  have extra (h : finish) : f 0 g=f 0 e ∧ f 1 g=f 1 e :=
    T.cap (i := 0) (m := b) (by omega) (.inr (.inr ⟨h,rfl,rfl,rfl,rfl⟩))
  apply ends hd T cover
  apply bottom (f 0) (T.cap (i := 0) (m := b) (by omega) (.inl ⟨rfl,rfl,rfl⟩)).1
    (T.cap (i := 0) (m := c) (by omega) (.inr (.inl ⟨rfl,rfl,rfl⟩))).1 (fun h => (extra h).1)
  · exact lastCap hd T (m := b) hu hm (.inl ⟨rfl,by rw [endpoint,ite_eq_left last],rfl⟩)
  · exact lastCap hd T (m := c) hw hn (.inr (.inl ⟨rfl,by rw [endpoint,ite_eq_left last],rfl⟩))
  · intro h
    obtain ⟨_,a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄⟩ := clear h
    exact (up g a₁ a₂ a₃ a₄ (fin h).1 ev).symm.trans
      ((extra h).2.trans (up e b₁ b₂ b₃ b₄ (fin h).2 ev))
  · intro x hx xu xm xw xn more
    refine (T.free (i := 0) (by omega) hx ?_).trans (up x xu xm xw xn hx ev)
    rintro ⟨j,y,t,h,r⟩
    change (j=b ∧ y=u ∧ t=m) ∨ (j=c ∧ y=w ∧ t=n) ∨
      (finish ∧ 0=0 ∧ j=b ∧ y=g ∧ t=e) at h
    grind

end PairStrips

section Lines
variable {a b t : V A} {r : Nat}
theorem oneHole (p : Period (A := A) t r) (F : V A → Int) (o : V A)
    (step : ∀ x, CyclicMember A t x → A.add o x ≠ o →
      F (A.add o x) = F (A.add (A.add o x) t)) {x} (hx : CyclicMember A t x) :
    F (A.add o x) = F o := by
  obtain ⟨i,hi,rfl⟩ := repIn p hx
  by_cases z : i=0
  · simp only [z,multiple,A.add_zero]
  have h := interval (fun j => F (A.add o (multiple A t j))) (Nat.le_of_lt hi) (by
    intro j lo hj
    rw [← line]
    apply step _ (inMult (A := A) t j)
    intro e
    have bad := modIn p hj p.pos (A.add_left_cancel (e.trans (A.add_zero o).symm))
    omega)
  rw [p.close,A.add_zero] at h
  exact h

theorem twoGrid {L : LayerChart A S a} (idx : (quotient A a).B.order=2)
    (out : ¬ CyclicMember A a b) (hb : ComplementMember A S a b)
    (p : Period (A := A) (shift L) r) {x} (hx : ComplementMember A S a x) :
    ∃ i, i<r ∧ (multiple A (shift L) i=x ∨ A.add b (multiple A (shift L) i)=x) := by
  rcases twoSheet idx out x with h | ⟨y,hy,e⟩
  · obtain ⟨i,hi,g⟩ := repIn p ((L.intersection x).mp ⟨hx,h⟩)
    exact ⟨i,hi,.inl g⟩
  · obtain ⟨i,hi,g⟩ := repIn p ((L.intersection y).mp ⟨diff (hcl S a) hb hx e,hy⟩)
    exact ⟨i,hi,.inr (by rw [g,e])⟩

theorem wideTwo (B : ZeroInvBaselines) (D : Directions A S) {i j : Fin 3} (ij : i ≠ j)
    (idx : (quotient A (D.dir i)).B.order=2) (out : ¬ CyclicMember A (D.dir i) (D.dir j))
    {L : LayerChart A S (D.dir i)} (p : Period (A := A) (shift L) r)
    (failure : ¬ HasThreeHamiltonDecomp A S) : 9 ≤ r := by
  apply Nat.le_of_not_lt
  intro small
  apply failure
  apply B.smallQuartic A S _ (D.named i) (noDouble D i)
  let X := multiple A (shift L)
  refine ⟨fun k => if k.val<8 then X k.val else A.add (D.dir j) (X (k.val-8)),fun x hx => ?_⟩
  obtain ⟨n,hn,e | e⟩ := twoGrid idx out (horiz D ij.symm) p hx
  · exact ⟨⟨n,by omega⟩,by change (if n<8 then X n else _) = _; rw [ite_eq_left (by omega : n<8)]; exact e⟩
  · refine ⟨⟨n+8,by omega⟩,?_⟩
    change (if n+8<8 then _ else A.add _ (X (n+8-8)))=_
    rw [ite_eq_right (by omega : ¬ n+8<8),Nat.add_sub_cancel]; exact e

theorem outsidePlus (out : ¬ CyclicMember A a b) {x y} (hx : CyclicMember A a x)
    (hy : CyclicMember A a y) : x ≠ A.add b y := by
  intro e
  exact out (diff (cycCl (A := A) a) hy hx ((A.add_comm _ _).trans e.symm))

theorem tm {L : LayerChart A S a} (i : Nat) :
    ComplementMember A S a (multiple A (shift L) i) ∧ CyclicMember A a (multiple A (shift L) i) :=
  (L.intersection _).mpr (inMult (A := A) _ _)
end Lines


section Inside
variable {a b t w : V A} {r l : Nat}

theorem intervals3 (p : Period (A := A) t r) (lo : 0<l) (hi : l+l<r)
    (F : V A → Int) (o : V A)
    (free : ∀ x, CyclicMember A t x → A.add o x ≠ o →
      A.add o x ≠ A.add o (multiple A t l) → A.add o x ≠ A.add o (multiple A t (l+l)) →
      F (A.add o x) = F (A.add (A.add o x) t)) :
    let y := A.add o (multiple A t l)
    let z := A.add o (multiple A t (l+l))
    F (A.add o t)=F y ∧ F (A.add y t)=F z ∧ F (A.add z t)=F o := by
  let g i := F (A.add o (multiple A t i))
  have step (i) (ib : i<r) (nz : 0<i) (n : i≠l) (m : i≠l+l) : g i = g (i+1) := by
    unfold g
    rw [← line]
    exact free _ (inMult (A := A) _ _) (fun e => (Nat.ne_of_gt nz)
      (modIn p ib p.pos (A.add_left_cancel (e.trans (A.add_zero o).symm))))
      (fun e => n (modIn p ib (by omega) (A.add_left_cancel e)))
      (fun e => m (modIn p ib hi (A.add_left_cancel e)))
  have h := interval g (show 1 ≤ l by omega) (fun i u v => step i (by omega) u (by omega) (by omega))
  have j := interval g (show l+1 ≤ l+l by omega) (fun i u v => step i (by omega) (by omega) (by omega) (by omega))
  have k := interval g (show l+l+1 ≤ r by omega) (fun i u v => step i v (by omega) (by omega) (by omega))
  have e : multiple A t 1=t := A.zero_add _
  dsimp only [g] at h j k
  rw [e] at h
  rw [p.close,A.add_zero] at k
  exact ⟨h,by rw [line]; exact j,by rw [line]; exact k⟩

theorem convSheet (p : Period (A := A) t r) (F : V A → Int) {o : V A}
    (h : CyclicMember A t o) (free : ∀ x, CyclicMember A t x → F x=F (A.add x t)) :
    F o = F A.zero := by
  have e := oneHole p F A.zero (fun x hx _ => free _ (.plus .zero hx)) h
  rwa [A.zero_add] at e

theorem insideBoundary {L : LayerChart A S a} (hd : 2≤L.d)
    (idx : (quotient A a).B.order=2) (ob : ¬ CyclicMember A a b)
    (hb : ComplementMember A S a b)
    (p : Period (A := A) (shift L) r) (lo : 0<l) (hi : l+l<r)
    {c v z : V A} (ec : multiple A (shift L) l=c)
    (hw : CyclicMember A (shift L) w) (ev : A.add w c=v) (ez : A.add v c=z)
    (i j : Fin 3)
    (dis : [twice A b,b,A.add b c,w,v,z].Nodup)
    (f : Nat → V A → Int)
    (T : VerticalTest L (duo A i j (twice A b) b (A.add b c) w v z False b b) f) :
    Uniform L f := by
  let t := shift L
  let M := CyclicMember A t
  let K := CyclicMember A a
  let H := ComplementMember A S a
  let u := twice A b
  let y := A.add b c
  let F := f 0
  let J := duo A i j u b y w v z False b b
  have uh : H u := (hcl S a).plus hb hb
  have mu : M u := (L.intersection _).mp ⟨uh,doubleIn idx b⟩
  have mc : M c := ec ▸ inMult (A := A) t l
  have mv : M v := ev ▸ CyclicMember.plus hw mc
  have mz : M z := ez ▸ CyclicMember.plus mv mc
  have mem {x} (h : M x) : H x ∧ K x := (L.intersection x).mpr h
  have yh : H y := (hcl S a).plus hb (mem mc).1
  have apart {x s} (hx : M x) (hs : M s) : x ≠ A.add b s :=
    outsidePlus ob (mem hx).2 (mem hs).2
  have nb {x} (hx : M x) : x ≠ b := fun e => ob (e ▸ (mem hx).2)
  obtain ⟨s,q,cover,_⟩ := duoStrands T dis ⟨uh,yh,(mem hw).1,(mem mz).1⟩
  apply ends hd T cover
  have dis' : [u,b,y,w,v,z].Nodup := dis
  simp at dis'
  have no {x} (ne : x ≠ u ∧ x ≠ b ∧ x ≠ w ∧ x ≠ v) : ¬ touches J 0 x := by
    rintro ⟨k,s₁,t₁,h,e⟩
    change (k=i ∧ s₁=u ∧ t₁=b) ∨ (k=j ∧ s₁=w ∧ t₁=v) ∨ (False ∧ _) at h
    grind
  have outside {x} (hx : H x) (e : x≠u ∧ x≠b ∧ x≠y ∧ x≠w ∧ x≠v ∧ x≠z) :
      F x=F (A.add x t) := by
    apply straight hd T hx
    rintro l' _ ⟨k',s',t',h,r'⟩
    unfold duo lane endpoint at h
    grind
  have bot₁ : F u=F b := (T.cap (i := 0) (m := i) (x := u) (y := b)
    (by omega) (.inl ⟨rfl,rfl,rfl⟩)).1
  have bot₂ : F w=F v := (T.cap (i := 0) (m := j) (x := w) (y := v)
    (by omega) (.inr (.inl ⟨rfl,rfl,rfl⟩))).1
  have top₁ := lastCap hd T (m := i) (x := endpoint u y (L.d-2))
    (by unfold endpoint; split <;> assumption) hb (.inl ⟨rfl,rfl,rfl⟩)
  have top₂ := lastCap hd T (m := j) (x := endpoint w z (L.d-2))
    (by unfold endpoint; split; exact (mem hw).1; exact (mem mz).1)
    (mem mv).1 (.inr (.inl ⟨rfl,rfl,rfl⟩))
  have by₁ : F y = F (A.add (endpoint y u L.d) t) := along hd T s (no (by grind))
  have bz₁ : F z = F (A.add (endpoint z w L.d) t) := along hd T q (no (by grind))
  have yfree (x) (hx : M x) (ne : A.add b x ≠ b) (ny : A.add b x ≠ y) :
      F (A.add b x)=F (A.add (A.add b x) t) :=
    outside ((hcl S a).plus hb (mem hx).1) ⟨(apart mu hx).symm,ne,ny,
      (apart hw hx).symm,(apart mv hx).symm,(apart mz hx).symm⟩
  have yy := intervals3 p lo hi F b (fun x hx ne ny _ =>
    yfree x hx ne (by rw [ec] at ny; exact ny))
  dsimp only at yy
  rw [ec] at yy
  have nz : A.add b (multiple A t (l+l)) ≠ b := fun e =>
    (show l+l ≠ 0 by omega) (modIn p hi p.pos (A.add_left_cancel (e.trans (A.add_zero b).symm)))
  have ny : A.add b (multiple A t (l+l)) ≠ y := by
    intro e
    have h : multiple A t (l+l) = multiple A t l := (A.add_left_cancel e).trans ec.symm
    exact (show l+l ≠ l by omega) (modIn p hi (by omega) h)
  have nextY := yfree _ (inMult (A := A) t _) nz ny
  have y1 : F (A.add b t)=F y := yy.1
  have y2 : F (A.add y t)=F b := yy.2.1.trans (nextY.trans yy.2.2)
  have X : F u=F (A.add u t) ∧ F y=F (A.add y t) := by
    change F (A.add (endpoint u y (L.d-2)) t)=F (A.add b t) at top₁
    unfold endpoint at top₁ by₁
    split at top₁ <;> split at by₁ <;> first | omega | grind
  have xx := intervals3 p lo hi F w (by
    intro x hx ne nv nz'
    rw [ec,ev] at nv
    rw [multAdd,ec,← A.add_assoc,ev,ez] at nz'
    have h : M (A.add w x) := .plus hw hx
    by_cases e : A.add w x = u
    · rw [e]; exact X.1
    · exact outside (mem h).1 ⟨e,nb h,apart h mc,ne,nv,nz'⟩)
  dsimp only at xx
  rw [multAdd,ec,← A.add_assoc w c c,ev,ez] at xx
  have z1 : F (A.add w t)=F v := xx.1
  have z2 : F (A.add v t)=F z := xx.2.1
  have z3 : F (A.add z t)=F w := xx.2.2
  have Z : F z=F w := by
    change F (A.add (endpoint w z (L.d-2)) t)=F (A.add v t) at top₂
    unfold endpoint at top₂ bz₁
    split at top₂ <;> split at bz₁ <;> first | omega | grind
  have zero {x} (hx : M x) : F x = F A.zero := by
    apply convSheet p F hx
    intro s hs
    by_cases r₁ : s = u
    · rw [r₁]; exact X.1
    by_cases r₂ : s = w
    · rw [r₂]; exact bot₂.trans z1.symm
    by_cases r₃ : s = v
    · rw [r₃]; exact bot₂.symm.trans (Z.symm.trans z2.symm)
    by_cases r₄ : s = z
    · rw [r₄]; exact Z.trans z3.symm
    exact outside (mem hs).1 ⟨r₁,nb hs,apart hs mc,r₂,r₃,r₄⟩
  intro x hx
  obtain ⟨n,_,e | e⟩ := twoGrid idx ob hb p hx
  · rw [← e]; exact zero (inMult (A := A) _ _)
  · rw [← e]
    refine (oneHole p F b ?_ (inMult (A := A) _ _)).trans (bot₁.symm.trans (zero mu))
    intro s hs ne
    by_cases e : A.add b s=y
    · rw [e]; exact X.2
    · exact yfree _ hs ne e


theorem insideCase (D : Directions A S) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ea : D.dir i = a) (L : LayerChart A S a) (hd : 2≤L.d)
    (idx : (quotient A a).B.order=2) (ob : ¬ CyclicMember A a (D.dir j))
    (ic : CyclicMember A a (D.dir k))
    (bc : CyclicMember A (D.dir j) (twice A (D.dir k)))
    (cb : CyclicMember A (D.dir k) (twice A (D.dir j)))
    (p : Period (A := A) (shift L) r) (hr : 9≤r)
    (lo : 0<l) (hi : l+l<r) (ec : multiple A (shift L) l=D.dir k) :
    HasThreeHamiltonDecomp A S := by
  subst a
  let b := D.dir j
  let c := D.dir k
  let U (x : Fin r) := multiple A (shift L) x.val
  obtain ⟨x,v0,w0,z0⟩ := inside_strip_centre A hr U p.inj b c
  let v := U x
  let w := A.add v (A.neg c)
  let z := A.add v c
  let u := A.add b b
  let y := A.add b c
  have wc : A.add w c = v := by unfold w; rw [A.add_assoc,A.add_left_neg,A.add_zero]
  have vh := tm (L := L) x.val
  have hb := horiz D ij.symm
  have hc := horiz D ik.symm
  have H := hcl S (D.dir i)
  have wh := H.plus vh.1 (H.minus hc)
  have zh := H.plus vh.1 hc
  have wk : CyclicMember A (D.dir i) w := .plus vh.2 (.minus ic)
  have zk : CyclicMember A (D.dir i) z := .plus vh.2 ic
  have nz (s : Fin 3) : D.dir s ≠ A.zero := by
    obtain ⟨q,e⟩ := D.named s; exact e ▸ S.gens_ne_zero q
  have forward (s : Fin 3) (x : V A) : A.add x (D.dir s) ≠ x :=
    fun e => nz s (A.add_left_cancel (e.trans (A.add_zero _).symm))
  have nb {x} (h : CyclicMember A (D.dir i) x) : x ≠ b := by
    intro e
    rw [e] at h
    exact ob h
  have ny {x} (h : CyclicMember A (D.dir i) x) : x ≠ y := outsidePlus ob h ic
  have dis : [u,b,y,w,v,z].Nodup := by
    have ub : u≠b := forward j b
    have uy : u≠y := fun e => (D.distinct j k jk).1 (A.add_left_cancel e)
    have yb : y≠b := forward k b
    have wv : w≠v := fun e => forward k w (wc.trans e.symm)
    have zv : z≠v := forward k v
    have wz : w≠z := fun e => stepLong (A := A) c (noDouble D k) w
      (by rw [wc]; exact e.symm)
    have nw := nb wk
    have nv : v≠b := nb vh.2
    have nz' := nb zk
    have yw := ny wk
    have yv : v≠y := ny vh.2
    have yz := ny zk
    have a₁ : w≠u := w0.2
    have a₂ : v≠u := v0.2
    have a₃ : z≠u := z0.2
    simp
    grind
  let F := faceAt D jk A.zero
  let J := duo A j k u b y w v z False b b
  have legal : Legal L i (fun _ => F) J := by
    apply duoLegal ij.symm ik.symm dis (fun h => False.elim h)
      ⟨H.plus hb hb,hb,H.plus hb hc,wh,vh.1,zh⟩
    · intro _ _
      refine ⟨(F.regular j).symm (original D jk rfl ⟨nz j,?_⟩),fun _ =>
        (F.regular j).symm (moved D jk rfl (.inr (A.zero_add _).symm))⟩
      rw [A.zero_add]; exact (D.distinct j k jk).1
    · intro _ _
      exact ⟨other D jk wc ⟨w0.1,by rw [A.zero_add]; exact nb wk⟩,fun _ =>
        (F.regular k).symm (other D jk rfl ⟨v0.1,by rw [A.zero_add]; exact nb vh.2⟩)⟩
    · exact fun h => False.elim h
  have base : ∀ _ : Nat, Base F i (D.dir i) := fun _ => paintBase D ij ik jk _
  refine complete L hd base legal (insideBoundary hd idx ob hb p lo hi ec
    ((L.intersection _).mp ⟨wh,wk⟩) wc rfl j k dis) ?_
  intro q qi f T
  rcases exhaust i j k q ij ik jk with e | rfl | rfl
  · exact False.elim (qi e)
  · apply simpleRows base legal ij.symm T (fun _ _ => painted D ij ik jk .zero bc)
    · intro s x y u' v' h g
      unfold J duo lane at h g
      grind
    · exact fun _ _ => ⟨_,_,.inl ⟨rfl,rfl,rfl⟩⟩
  · apply simpleRows base legal ik.symm T (fun _ _ => paintedOther D ij ik jk .zero cb)
    · intro s x y u' v' h g
      unfold J duo lane at h g
      grind
    · exact fun _ _ => ⟨_,_,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩

theorem shortSign (p : Period (A := A) t r) (h : CyclicMember A t b) (long : twice A b ≠ A.zero) :
    ∃ e l, 0<l ∧ l+l<r ∧ multiple A t l=sign A e b := by
  obtain ⟨l,hl,eq⟩ := repIn p h
  have pos : l≠0 := by
    rintro rfl; exact long (by rw [← eq]; exact A.zero_add _)
  have ne : l+l≠r := fun en => long (by
    rw [twice,← eq,← multAdd,en,p.close])
  by_cases small : l+l<r
  · exact ⟨false,l,by omega,small,eq⟩
  · refine ⟨true,r-l,by omega,by omega,?_⟩
    change multiple A t (r-l)=A.neg b
    apply A.add_left_cancel (x := b)
    rw [A.add_right_neg,← eq,← multAdd,show l+(r-l)=r by omega,p.close]

end Inside

theorem resolve_cyclic2_inside
    (B : ZeroInvBaselines) (A : FinAbelianGroup) (S : SixRegCayley A)
    (D : Directions A S) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hord : (quotient A (D.dir a)).B.order = 2)
    (hc_in : CyclicMember A (D.dir a) (D.dir c))
    (hb_out : ¬ CyclicMember A (D.dir a) (D.dir b))
    (hcont : ∀ i, ∃ j, j ≠ i ∧ CyclicMember A (D.dir i) (A.add (D.dir j) (D.dir j))) :
    HasThreeHamiltonDecomp A S := by
  classical
  apply Classical.byContradiction
  intro fail
  have nc : ¬ CyclicGroup A := fun h => fail (B.circulants A S h)
  have gen := genTwo hord hb_out
  have db := doubleIn hord (D.dir b)
  have cb : CyclicMember A (D.dir c) (twice A (D.dir b)) :=
    (bothValues (D := D) hac.symm hbc.symm hab hcont).elim
      (fun h => sub h (evenRel nc gen db)) id
  have bc : CyclicMember A (D.dir b) (twice A (D.dir c)) :=
    (bothValues (D := D) hab.symm hbc hac hcont).elim (fun h => sub h (sub2 hc_in)) id
  obtain ⟨L⟩ := layersExist A S (D.dir a)
  have hd := L.proper (fun h => fail (B.indexTwo A S D a
    ⟨hord,gen _ (hcl S _) h (horiz D hab.symm)⟩))
  obtain ⟨r,p⟩ := periodExists (A := A) (shift L)
  have hr := wideTwo B D hab hord hb_out p fail
  have mt := (L.intersection _).mp ⟨horiz D hac.symm,hc_in⟩
  obtain ⟨e,l,lo,hi,eq⟩ := shortSign p mt (noDouble D c)
  obtain ⟨E,ea,eb,ec⟩ := chooseSigns D hab hac hbc false e
  change E.dir b = D.dir b at eb
  apply fail
  refine insideCase E hab hac hbc ea L hd hord ?_ ?_ ?_ ?_ p hr lo hi (eq.trans ec.symm)
  · rw [eb]; exact hb_out
  · rw [ec]; exact sub hc_in (signIn A e _).1
  · rw [eb,ec]; exact sub bc (sub2 (signIn A e _).1)
  · rw [eb,ec]; exact sub (signIn A e _).2 cb

theorem freshPoint {T : Type} {n : Nat} (f : Fin n → T)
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

theorem translate_eq (A : FinAbelianGroup) (x s y : Fin A.order) :
    A.add x s = y ↔ x = A.add y (A.neg s) := by
  constructor
  · rintro rfl
    rw [A.add_assoc, A.add_right_neg, A.add_zero]
  · rintro rfl
    rw [A.add_assoc, A.add_left_neg, A.add_zero]


section Nested
variable {a : V A} {L : LayerChart A S a} {b c : Fin 3}

def trio (A : FinAbelianGroup) (b c : Fin 3) (u m v w n z s t l : V A) : Band A :=
  fun i j x y => (j=b ∧ lane u m v i x y) ∨ (j=c ∧ lane w n z i x y) ∨
    (j=c ∧ lane s t l i x y)

theorem trioEnds {u m v w n z s t l : V A}
    (hd : 2≤L.d) (ev : L.d%2=0) (dis : [u,m,v,w,n,z,s,t,l].Nodup)
    (mem : ComplementMember A S a u ∧ ComplementMember A S a m ∧ ComplementMember A S a v ∧ ComplementMember A S a w ∧ ComplementMember A S a n ∧ ComplementMember A S a z ∧ ComplementMember A S a s ∧ ComplementMember A S a t ∧ ComplementMember A S a l)
    {f} (T : VerticalTest L (trio A b c u m v w n z s t l) f)
    (bottom : ∀ F : V A → Int, F u=F m → F w=F n → F s=F t →
      F (A.add u (shift L))=F (A.add m (shift L)) →
      F (A.add w (shift L))=F (A.add n (shift L)) →
      F (A.add s (shift L))=F (A.add t (shift L)) →
      (∀ x, ComplementMember A S a x → x≠u → x≠m → x≠w → x≠n → x≠s → x≠t →
        F x=F (A.add x (shift L))) → ∀ x, ComplementMember A S a x → F x=F A.zero) : Uniform L f := by
  let J := trio A b c u m v w n z s t l
  simp at dis
  obtain ⟨hu,hm,hv,hw,hn,hz,hs,ht,hl⟩ := mem
  have a₁ := laneStrand T (m := m) (k := b) hu hv (fun _ => .inl ⟨rfl,rfl,rfl⟩) (by
    rintro i _ _ ⟨j,x,y,h,e⟩; unfold trio lane endpoint at h; unfold endpoint at e; grind)
  have a₂ := laneStrand T (m := n) (k := c) hw hz (fun _ => .inr (.inl ⟨rfl,rfl,rfl⟩)) (by
    rintro i _ _ ⟨j,x,y,h,e⟩; unfold trio lane endpoint at h; unfold endpoint at e; grind)
  have a₃ := laneStrand T (m := t) (k := c) hs hl (fun _ => .inr (.inr ⟨rfl,rfl,rfl⟩)) (by
    rintro i _ _ ⟨j,x,y,h,e⟩; unfold trio lane endpoint at h; unfold endpoint at e; grind)
  have off (x) (p : ¬ (x=u ∨ x=m ∨ x=v)) (q : ¬ (x=w ∨ x=n ∨ x=z))
      (r : ¬ (x=s ∨ x=t ∨ x=l)) (i : Nat) : ¬ touches J i x := by
    rintro ⟨j,y₁,y₂,h,e⟩
    unfold J trio lane endpoint at h
    grind
  apply ends hd T
  · intro x
    by_cases p : x=u ∨ x=m ∨ x=v
    · exact .inl ⟨_,_,_,a₁,p⟩
    by_cases q : x=w ∨ x=n ∨ x=z
    · exact .inl ⟨_,_,_,a₂,q⟩
    by_cases r : x=s ∨ x=t ∨ x=l
    · exact .inl ⟨_,_,_,a₃,r⟩
    exact .inr (fun i _ _ => off x p q r i)
  have last : (L.d-2)%2=0 := by omega
  have top {x y : V A} {k} (hx : ComplementMember A S a x) (hy : ComplementMember A S a y) (h : ∀ i, i%2=0 → J i k x y) :=
    And.intro (T.cap (by omega) (h 0 rfl)).1 (lastCap hd T hx hy (h _ last))
  have p := top (k := b) hu hm (fun _ h => .inl ⟨rfl,by rw [endpoint,ite_eq_left h],rfl⟩)
  have q := top (k := c) hw hn (fun _ h => .inr (.inl ⟨rfl,by rw [endpoint,ite_eq_left h],rfl⟩))
  have r := top (k := c) hs ht (fun _ h => .inr (.inr ⟨rfl,by rw [endpoint,ite_eq_left h],rfl⟩))
  apply bottom (f 0) p.1 q.1 r.1 p.2 q.2 r.2
  intro x hx xu xm xw xn xs xt
  have free : ¬ touches J 0 x := by
    rintro ⟨j,y₁,y₂,h,e⟩
    simp [J,trio,lane,endpoint] at h
    grind
  by_cases xv : x=v
  · subst x; simpa only [endpoint,ite_eq_left ev] using along hd T a₁ free
  by_cases xz : x=z
  · subst x; simpa only [endpoint,ite_eq_left ev] using along hd T a₂ free
  by_cases xl : x=l
  · subst x; simpa only [endpoint,ite_eq_left ev] using along hd T a₃ free
  exact straight hd T hx (fun i _ => off x (by grind) (by grind) (by grind) i)

theorem tree {r : Nat} (P : Period (A := A) (shift L) r)
    (Q : DirectionQuotient A a) (K : QuotientChart Q.B c4Add)
    {m w n s t : V A} (em : Q.proj m=K.elem 1)
    (ew : Q.proj w=K.elem 2) (en : Q.proj n=K.elem 0)
    (es : Q.proj s=K.elem 3) (et : Q.proj t=K.elem 1)
    (hm : ComplementMember A S a m) (hw : ComplementMember A S a w) (hn : ComplementMember A S a n) (hs : ComplementMember A S a s) (ht : ComplementMember A S a t)
    (F : V A → Int) (a₁ : F A.zero=F m) (a₂ : F w=F n) (a₃ : F s=F t)
    (_b₁ : F (A.add A.zero (shift L))=F (A.add m (shift L)))
    (b₂ : F (A.add w (shift L))=F (A.add n (shift L)))
    (b₃ : F (A.add s (shift L))=F (A.add t (shift L)))
    (free : ∀ x, ComplementMember A S a x → x≠A.zero → x≠m → x≠w → x≠n → x≠s → x≠t →
        F x=F (A.add x (shift L))) :
    ∀ x, ComplementMember A S a x → F x=F A.zero := by
  let mov x := F x=F (A.add x (shift L))
  have fill {o} (ho : ComplementMember A S a o) (allS : ∀ x, ComplementMember A S a x → Q.proj x=Q.proj o → x≠o → mov x) :
      ∀ x, ComplementMember A S a x → Q.proj x=Q.proj o → F x=F o := by
    intro x hx e
    obtain ⟨z,hz,rfl⟩ := (Q.same _ _).mp e.symm
    have h := (L.intersection z).mp ⟨diff (hcl S a) ho hx rfl,hz⟩
    refine oneHole P F o ?_ h
    intro y hy ne
    obtain ⟨hh,cy⟩ := (L.intersection _).mpr hy
    exact allS _ ((hcl S _).plus ho hh) ((Q.same _ _).mpr ⟨_,cy,rfl⟩).symm ne
  have self {o} (ho : ComplementMember A S a o) (h : ∀ x, ComplementMember A S a x → Q.proj x=Q.proj o → F x=F o) : mov o :=
    (h _ ((hcl S a).plus ho (shift_in L))
      ((Q.same _ _).mpr ⟨_,inMult (A := A) _ _,rfl⟩).symm).symm
  have ez := Q.zero_eq.trans K.origin.symm
  have z1 : K.elem 0 ≠ K.elem 1 := fun e => (by decide : (0:Fin 4)≠1) (K.bijective.1 _ _ e)
  have z2 : K.elem 0 ≠ K.elem 2 := fun e => (by decide : (0:Fin 4)≠2) (K.bijective.1 _ _ e)
  have z3 : K.elem 0 ≠ K.elem 3 := fun e => (by decide : (0:Fin 4)≠3) (K.bijective.1 _ _ e)
  have o2 : K.elem 1 ≠ K.elem 2 := fun e => (by decide : (1:Fin 4)≠2) (K.bijective.1 _ _ e)
  have o3 : K.elem 1 ≠ K.elem 3 := fun e => (by decide : (1:Fin 4)≠3) (K.bijective.1 _ _ e)
  have t3 : K.elem 2 ≠ K.elem 3 := fun e => (by decide : (2:Fin 4)≠3) (K.bijective.1 _ _ e)
  have W := fill hw (by intro x hx e ne; apply free x hx <;> grind)
  have U := fill hs (by intro x hx e ne; apply free x hx <;> grind)
  have mn : mov n := a₂.symm.trans ((self hw W).trans b₂)
  have mt : mov t := a₃.symm.trans ((self hs U).trans b₃)
  have M := fill hm (by
    intro x hx e ne
    by_cases eq : x=t
    · exact eq.symm ▸ mt
    apply free x hx <;> grind)
  have Z := fill (o := A.zero) .zero (by
    intro x hx e ne
    by_cases eq : x=n
    · exact eq.symm ▸ mn
    apply free x hx <;> grind)
  have zz := Z n hn (en.trans ez.symm)
  have mm := M t ht (et.trans em.symm)
  intro x hx
  obtain ⟨j,hj⟩ := K.bijective.2 (Q.proj x)
  rcases (show ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 by decide) j with rfl | rfl | rfl | rfl
  · exact Z x hx (hj.symm.trans ez.symm)
  · exact (M x hx (hj.symm.trans em.symm)).trans a₁.symm
  · exact (W x hx (hj.symm.trans ew.symm)).trans (a₂.trans zz)
  · exact (U x hx (hj.symm.trans es.symm)).trans (a₃.trans (mm.trans a₁.symm))

end Nested


/-- The terminal square joins the two cosets. Every earlier layer supplies
one cut on each coset, so both detours can be made within that layer. -/
theorem down {a : V A} {L : LayerChart A S a} {k c : Fin 3}
    {R : Nat → Fact A S} {J : Band A} {f}
    (hd : 2 ≤ L.d) (B : ∀ i, Base (R i) k a) (D : Legal L k R J) (ck : c ≠ k)
    (T : HorizontalTest L R J c f)
    (unique : ∀ i, i+1<L.d → ∀ x y u v, J i c x y → J i c u v →
      Walk ((R i).edge c) x u → x=u ∧ y=v)
    (cover : ∀ i, i+1<L.d → ∀ x, ComplementMember A S a x →
      ∃ u v, J i c u v ∧ Walk ((R i).edge c) x u)
    (last : Spans (R (L.d-1)) c a) : Uniform L f := by
  have cuts (i : Nat) (hi : i+1<L.d) : Restored J c f i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro x y g
      obtain ⟨_,hx,_,e,_⟩ := D.avail hi g
      apply bypass (B i) ck hx e
      intro u v hu w uv ne
      apply uncut T (by omega) hu uv
      intro j p q hj ij h eq
      rcases ij with same | prev
      · subst j
        have toP : Walk ((R i).edge c) x p := by
          rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact w
          · exact .join w (.edge uv)
        obtain ⟨rfl,rfl⟩ := unique i hi x y p q g h toP
        exact False.elim (ne eq)
      · exact ih j (by omega) hj h
  have flat (i) (hi : i<L.d) : Flat (S := S) (a := a) ((R i).edge c) (f i) :=
    fun _ _ hx e => uncut T hi hx e (fun j _ _ hj _ g _ => cuts j hj g)
  let z := f (L.d-1) A.zero
  have go (n i : Nat) (hi : i<L.d) (endAt : L.d≤i+1+n) (x) (hx : ComplementMember A S a x) :
      f i x = z := by
    induction n generalizing i x with
    | zero =>
      obtain rfl : i=L.d-1 := by omega
      exact follow (B _) ck (flat _ hi) (last _ _ hx .zero) hx
    | succ n ih =>
      by_cases hit : i=L.d-1
      · subst i; exact follow (B _) ck (flat _ hi) (last _ _ hx .zero) hx
      have step : i+1<L.d := by omega
      obtain ⟨u,v,h,w⟩ := cover i step x hx
      exact (follow (B _) ck (flat _ hi) w hx).trans ((T.bridge step h).1.trans
        (ih _ step (by omega) _ (D.avail step h).2.1))
  exact fun i hi x hx => (go L.d i hi (by omega) x hx).trans
    (go L.d 0 (by omega) (by omega) _ .zero).symm

theorem nestedBoard (D : Directions A S) {a b c : Fin 3}
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (L : LayerChart A S (D.dir a)) (hd : 2≤L.d) (ev : L.d%2=0)
    (cb : CyclicMember A (D.dir b) (D.dir c))
    (db : CyclicMember A (D.dir c) (twice A (D.dir b)))
    (nb : ¬ CyclicMember A (D.dir c) (D.dir b))
    {r} (P : Period (A := A) (shift L) r)
    (Q : DirectionQuotient A (D.dir a)) (K : QuotientChart Q.B c4Add)
    (em : Q.proj (D.dir b)=K.elem 1)
    (w n z s t l o : V A)
    (wn : A.add w (D.dir c)=n) (nz : A.add n (D.dir c)=z)
    (st : A.add s (D.dir c)=t) (tl : A.add t (D.dir c)=l)
    (ew : Q.proj w=K.elem 2) (en : Q.proj n=K.elem 0)
    (es : Q.proj s=K.elem 3) (et : Q.proj t=K.elem 1)
    (nc : CyclicMember A (D.dir c) n) (nt : A.add n (D.dir b)=t)
    (ho : ComplementMember A S (D.dir a) o)
    (dis : [A.zero,D.dir b,twice A (D.dir b),w,n,z,s,t,l].Nodup)
    (ok : (o≠A.zero ∧ A.add o (D.dir c)≠A.zero) ∧
      (o≠w ∧ A.add o (D.dir b)≠w) ∧ (o≠s ∧ A.add o (D.dir b)≠s)) :
    HasThreeHamiltonDecomp A S := by
  classical
  let m := D.dir b
  let v := twice A m
  let J := trio A b c A.zero m v w n z s t l
  let R (i : Nat) := if i+1=L.d then faceAt D bc o else initial D
  have base (i) : Base (R i) a (D.dir a) := by
    unfold R
    split
    · exact paintBase D ab ac bc o
    · exact fun _ _ => Iff.rfl
  let H := ComplementMember A S (D.dir a)
  have cl := hcl S (D.dir a)
  have hm : H m := horiz D ab.symm
  have hc := horiz D ac.symm
  have hn : H n := incl cl hc nc
  have ht : H t := nt ▸ cl.plus hn hm
  have hw : H w := diff cl hc hn ((A.add_comm _ _).trans wn)
  have hs : H s := diff cl hc ht ((A.add_comm _ _).trans st)
  have hv : H v := cl.plus hm hm
  have hz : H z := nz ▸ cl.plus hn hc
  have hl : H l := tl ▸ cl.plus ht hc
  have avail (i j : Nat) (hi : i+1<L.d) (hj : j=i ∨ j=i+1) :
      (R j).edge b (endpoint A.zero v i) m ∧
      (R j).edge c (endpoint w z i) n ∧ (R j).edge c (endpoint s l i) t := by
    unfold R
    split
    · simp only [endpoint,ite_eq_left (show i%2=0 by omega)]
      exact ⟨original D bc (A.zero_add _) ⟨ok.1.1.symm,ok.1.2.symm⟩,
        other D bc wn ⟨ok.2.1.1.symm,ok.2.1.2.symm⟩,other D bc st ⟨ok.2.2.1.symm,ok.2.2.2.symm⟩⟩
    · unfold endpoint
      split
      · exact ⟨.inl (A.zero_add _),.inl wn,.inl st⟩
      · exact ⟨.inr rfl,.inr nz,.inr tl⟩
  have legal : Legal L a R J := by
    have dis' : [A.zero,m,v,w,n,z,s,t,l].Nodup := dis
    simp at dis'
    constructor
    · intro i j x y hi g
      have p := avail i i hi (.inl rfl)
      have q := avail i (i+1) hi (.inr rfl)
      rcases g with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact ⟨ab.symm,by unfold endpoint; split; exact .zero; exact hv,hm,p.1,q.1⟩
      · exact ⟨ac.symm,by unfold endpoint; split <;> assumption,hn,p.2.1,q.2.1⟩
      · exact ⟨ac.symm,by unfold endpoint; split <;> assumption,ht,p.2.2,q.2.2⟩
    · intro i j x y k u v' _ h g e
      unfold J trio lane endpoint at h g
      grind
    · intro i j x y k u v' _ h g e
      unfold J trio lane endpoint at h g
      unfold SameUndirEdge at e
      have parity : (i%2=0 ↔ (i+1)%2≠0) := by omega
      grind
  refine complete L hd base legal (fun f T => trioEnds hd ev dis
    ⟨.zero,hm,hv,hw,hn,hz,hs,ht,hl⟩ T (tree P Q K em ew en es et hm hw hn hs ht)) ?_
  intro j ja f T
  rcases exhaust a b c j ab ac bc with e | rfl | jc
  · exact False.elim (ja e)
  · apply simpleRows base legal ab.symm T
    · intro i _
      unfold R
      split
      · exact painted D ab ac bc ho (.plus cb cb)
      · exact plain D ab ac bc cb
    · intro i x y p q h g
      unfold J trio lane at h g
      grind
    · exact fun _ _ => ⟨_,_,.inl ⟨rfl,rfl,rfl⟩⟩
  · subst j
    let E := directionEdge A (D.dir c)
    have left (i) : Walk E (endpoint w z i) n := by
      unfold endpoint; split
      · exact .edge (.inl wn)
      · exact .edge (.inr nz)
    have right (i) : Walk E (endpoint s l i) t := by
      unfold endpoint; split
      · exact .edge (.inl st)
      · exact .edge (.inr tl)
    have sep (i) : ¬ Walk E (endpoint w z i) (endpoint s l i) := by
      intro p
      obtain ⟨h,hc',eq⟩ := (directionWalk _ n t).mp (.join (.back (left i)) (.join p (right i)))
      exact nb (A.add_left_cancel (eq.trans nt.symm) ▸ hc')
    apply down hd base legal ac.symm T
    · intro i hi x y u v' h g path
      rw [show R i=initial D from ite_eq_right (by omega : ¬ i+1=L.d)] at path
      change Walk E x u at path
      have no : ¬ Walk E (endpoint s l i) (endpoint w z i) := fun p => sep i (.back p)
      have no' := sep i
      unfold J trio lane at h g
      grind
    · intro i hi x hx
      rw [show R i=initial D from ite_eq_right (by omega : ¬ i+1=L.d)]
      obtain ⟨h,ch,eq | eq⟩ := splitH D ac ab bc.symm db hn hx
      · exact ⟨_,_,.inr (.inl ⟨rfl,rfl,rfl⟩),
          .back (.join (left i) ((directionWalk _ _ _).mpr ⟨_,ch,eq⟩))⟩
      · rw [nt] at eq
        exact ⟨_,_,.inr (.inr ⟨rfl,rfl,rfl⟩),
          .back (.join (right i) ((directionWalk _ _ _).mpr ⟨_,ch,eq⟩))⟩
    · rw [show R (L.d-1)=faceAt D bc o from ite_eq_left (by omega : L.d-1+1=L.d)]
      exact paintedOther D ab ac bc ho db


theorem fourthParity {a b : V A} (nc : ¬ CyclicGroup A) (gen : Pair A a b)
    (h : CyclicMember A a (twice A (twice A b))) :
    CyclicMember A (twice A a) (twice A (twice A b)) ∧ ¬ CyclicMember A (twice A a) a := by
  have no (x : V A) (hx : CyclicMember A (twice A a) x)
      (eq : A.add x a = twice A (twice A b)) : False := by
    obtain ⟨u,hu,rfl⟩ := half hx
    let z := A.add (twice A b) (A.neg u)
    have za : twice A z = a := calc
      _ = A.add (twice A (twice A b)) (A.neg (twice A u)) := by
        unfold z twice; rw [A.neg_add]; ac_rfl
      _ = a := by rw [← eq,A.add_comm (twice A u),A.add_assoc,A.add_right_neg,A.add_zero]
    have uz : CyclicMember A (twice A z) u := by rw [za]; exact hu
    obtain ⟨v,hv,vv⟩ := half uz
    let g := A.add b (A.neg v)
    have gz : twice A g = z := calc
      _ = A.add (twice A b) (A.neg (twice A v)) := by
        unfold g twice; rw [A.neg_add]; ac_rfl
      _ = z := by rw [vv] <;> rfl
    have z' : CyclicMember A g z := gz ▸ dbl (A := A) g
    have a' : CyclicMember A g a := za ▸ CyclicMember.plus z' z'
    have b' : CyclicMember A g b := by
      have r := CyclicMember.plus (CyclicMember.generator (A := A) (s := g)) (sub z' hv)
      simpa only [g,A.add_assoc,A.add_left_neg,A.add_zero] using r
    exact nc ⟨g,gen _ (cycCl (A := A) g) a' b'⟩
  rcases splitEven h with p | ⟨x,hx,eq⟩
  · exact ⟨p,fun bad => no _ (.plus p (.minus bad)) (by rw [A.add_assoc,A.add_left_neg,A.add_zero])⟩
  · exact False.elim (no x hx eq)

theorem quadruple (x : V A) (i : Nat) :
    multiple A (twice A (twice A x)) i = multiple A x (4*i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [multiple,ih,Nat.mul_succ,multAdd]
    simp only [multiple,A.zero_add,twice,A.add_assoc]

theorem nested (B : ZeroInvBaselines) (D : Directions A S) {a b c : Fin 3}
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (Q : DirectionQuotient A (D.dir a)) (K : QuotientChart Q.B c4Add)
    (em : Q.proj (D.dir b)=K.elem 1) (ec : Q.proj (D.dir c)=K.elem 2)
    (cb : CyclicMember A (D.dir b) (D.dir c))
    (db : CyclicMember A (D.dir c) (twice A (D.dir b)))
    (nb : ¬ CyclicMember A (D.dir c) (D.dir b))
    (no : ¬ CyclicMember A (D.dir b) (D.dir a))
    (evenK : ∀ x, CyclicMember A (D.dir b) x → CyclicMember A (D.dir a) x →
      CyclicMember A (twice A (D.dir a)) x)
    (ne : ¬ CyclicMember A (twice A (D.dir a)) (D.dir a))
    (four : CyclicMember A (D.dir a) (twice A (twice A (D.dir b)))) :
    HasThreeHamiltonDecomp A S := by
  classical
  let m := D.dir b
  let y := D.dir c
  let v := twice A m
  have cl := hcl S (D.dir a)
  have hm := horiz D ab.symm
  obtain ⟨L⟩ := layersExist A S (D.dir a)
  have hd := L.proper (fun h => no (whole D ab ac bc cb h))
  have ev := evenOf ne (evenK _ (whole D ab ac bc cb (shift_in L)) (inMult (A := A) _ L.d))
  obtain ⟨q,p⟩ := periodExists (A := A) m
  by_cases small : q≤16
  · apply B.smallQuartic A S _ (D.named a) (noDouble D a)
    refine ⟨fun i => multiple A m i.val,fun x hx => ?_⟩
    obtain ⟨j,hj,e⟩ := repIn p (whole D ab ac bc cb hx)
    exact ⟨⟨j,by omega⟩,e⟩
  obtain ⟨r,P⟩ := periodExists (A := A) (shift L)
  let U (i : Fin 5) := multiple A (twice A v) i.val
  have inj : Function.Injective U := by
    intro i j h
    unfold U v at h
    rw [quadruple,quadruple] at h
    have e := modIn p (i := 4*i.val) (j := 4*j.val) (by omega) (by omega) h
    exact Fin.ext (by omega)
  obtain ⟨i,good⟩ := freshPoint U inj [A.zero,A.add v y,A.add v (A.neg y)] (by change 3 < 5; decide)
  let n := U i
  let w := A.add n (A.neg y)
  let z := A.add n y
  let t := A.add n m
  let s := A.add w m
  let l := A.add z m
  have E : n≠A.zero ∧ n≠A.add v y ∧ n≠A.add v (A.neg y) := by simpa using good
  have wn : A.add w y=n := by unfold w; rw [A.add_assoc,A.add_left_neg,A.add_zero]
  have nc : CyclicMember A y n := sub (.plus db db) (inMult (A := A) _ _)
  have hin : CyclicMember A (D.dir a) n := sub four (inMult (A := A) _ _)
  have en := ((Q.kernel _).mp hin).trans K.origin.symm
  have ew : Q.proj w=K.elem 2 := by
    apply Q.B.add_right_cancel (x := Q.proj y)
    rw [← Q.add_eq,wn,en,show Q.proj y=K.elem 2 from ec,K.plus] <;> rfl
  have ez : Q.proj z=K.elem 2 := by
    change Q.proj (A.add n (D.dir c))=_
    rw [Q.add_eq,en,ec,K.plus] <;> rfl
  have es : Q.proj s=K.elem 3 := by
    change Q.proj (A.add w (D.dir b))=_
    rw [Q.add_eq,ew,em,K.plus] <;> rfl
  have et : Q.proj t=K.elem 1 := by
    change Q.proj (A.add n (D.dir b))=_
    rw [Q.add_eq,en,em,K.plus] <;> rfl
  have sep : [A.zero,m,v,w,n,z,s,t,l].Nodup := by
    have mm : Q.proj m=K.elem 1 := em
    have e0 := Q.zero_eq.trans K.origin.symm
    have ev' : Q.proj v=K.elem 2 := by unfold v twice; rw [Q.add_eq,mm,K.plus] <;> rfl
    have el : Q.proj l=K.elem 3 := by unfold l; rw [Q.add_eq,ez,mm,K.plus] <;> rfl
    have d1 : v≠w := by
      intro h; exact E.2.1 (by rw [h,wn])
    have d2 : v≠z := fun h => E.2.2 ((translate_eq A n y v).mp h.symm)
    have d3 : w≠z := fun h => stepLong (A := A) _ (noDouble D c) w
      (by change A.add (A.add w y) y=w; rw [wn]; exact h.symm)
    have d4 : s≠l := fun h => d3 (A.add_right_cancel h)
    have d5 : m≠t := fun h => E.1 (A.add_right_cancel (h.symm.trans (A.zero_add m).symm))
    have d6 := E.1
    have diffK (i j : Fin 4) (ne : i≠j) : K.elem i ≠ K.elem j :=
      fun e => ne (K.bijective.1 _ _ e)
    have p01 := diffK 0 1 (by decide)
    have p02 := diffK 0 2 (by decide)
    have p03 := diffK 0 3 (by decide)
    have p12 := diffK 1 2 (by decide)
    have p13 := diffK 1 3 (by decide)
    have p23 := diffK 2 3 (by decide)
    simp
    grind (splits := 40) only
  obtain ⟨j,ok⟩ := nested_terminal_origin A (show 6<q by omega)
    (fun i => multiple A m i.val) p.inj m y A.zero w s
  exact nestedBoard D ab ac bc L hd ev cb db nb P Q K em w n z s t l _ wn rfl
    (by change A.add (A.add w m) y=A.add n m; rw [← wn]; ac_rfl)
    (by change A.add (A.add n m) y=A.add (A.add n y) m; ac_rfl)
    ew en es et nc rfl (incl cl hm (inMult (A := A) _ j.val)) sep ok


theorem resolve_cyclic4_quotient
    (B : ZeroInvBaselines)
    (houtside : ∀ (A : FinAbelianGroup) (S : SixRegCayley A)
      (D : ZeroInv.Directions A S) (a b c : Fin 3),
      a ≠ b → a ≠ c → b ≠ c →
      (ZeroInv.quotient A (D.dir a)).B.order = 2 →
      ¬ ZeroInv.CyclicMember A (D.dir a) (D.dir b) →
      ¬ ZeroInv.CyclicMember A (D.dir a) (D.dir c) →
      (∀ i, ∃ j, j ≠ i ∧ ZeroInv.CyclicMember A (D.dir i) (A.add (D.dir j) (D.dir j))) →
      HasThreeHamiltonDecomp A S)
    (A : FinAbelianGroup) (S : SixRegCayley A)
    (D : ZeroInv.Directions A S) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcont : ∀ i, ∃ j, j ≠ i ∧ ZeroInv.CyclicMember A (D.dir i) (A.add (D.dir j) (D.dir j)))
    (Q : ZeroInv.DirectionQuotient A (D.dir a))
    (K : ZeroInv.QuotientChart Q.B ZeroInv.c4Add)
    (hb : Q.proj (D.dir b) = K.elem 1)
    (hc : Q.proj (D.dir c) = K.elem 2) :
    HasThreeHamiltonDecomp A S := by
  classical
  by_cases cyc : CyclicGroup A
  · exact B.circulants A S cyc
  let x := D.dir a
  let y := D.dir b
  let z := D.dir c
  let M := CyclicMember A
  let v := twice A y
  have py : Q.proj y=K.elem 1 := hb
  have pz : Q.proj z=K.elem 2 := hc
  have pv : Q.proj v=K.elem 2 := by unfold v twice; rw [Q.add_eq,py,K.plus] <;> rfl
  have eq0 := Q.zero_eq.trans K.origin.symm
  have gen : Pair A x y := by
    intro P cl ax by' u
    have lift {w j} (pw : P w) (ew : Q.proj w=K.elem j) (eu : K.elem j=Q.proj u) : P u := by
      obtain ⟨k,hk,rfl⟩ := (Q.same _ _).mp (ew.trans eu)
      exact cl.plus pw (incl cl ax hk)
    obtain ⟨i,hi⟩ := K.bijective.2 (Q.proj u)
    rcases (show ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 by decide) i with rfl | rfl | rfl | rfl
    · exact lift cl.zero eq0 hi
    · exact lift by' py hi
    · exact lift (cl.plus by' by') pv hi
    · exact lift (cl.plus by' (cl.plus by' by'))
        (show Q.proj (A.add y v)=K.elem 3 by rw [Q.add_eq,py,pv,K.plus] <;> rfl) hi
  have no := noncyclic cyc gen
  have z2 : twice Q.B (Q.proj z)=Q.B.zero := by
    rw [twice,pz,K.plus]; exact K.origin
  have nc : ¬ M x z := fun h => (by decide : (2:Fin 4)≠0)
    (K.bijective.1 _ _ (pz.symm.trans (((Q.kernel _).mp h).trans K.origin.symm)))
  have nb : ¬ M z y := by
    intro h
    rcases twoValues z2 (Q.mapMember h) with e | e
    · exact (by decide : (1:Fin 4)≠0) (K.bijective.1 _ _ (py.symm.trans (e.trans K.origin.symm)))
    · exact (by decide : (1:Fin 4)≠2) (K.bijective.1 _ _ (py.symm.trans (e.trans pz)))
  have f4 : M x (twice A v) :=
    (Q.kernel _).mpr ((Q.add_eq _ _).trans (by rw [pv,K.plus]; exact K.origin))
  obtain ⟨even,ne⟩ := fourthParity cyc gen f4
  have ev (u) (hu : M y u) (ku : M x u) : M (twice A x) u := by
    suffices M (twice A v) u from sub even this
    have vv : ¬ M x v := fun h => (by decide : (2:Fin 4)≠0)
      (K.bijective.1 _ _ (pv.symm.trans (((Q.kernel _).mp h).trans K.origin.symm)))
    apply evenInside (cycCl (A := A) x) vv f4 ku
    rcases splitEven hu with h | ⟨w,hw,eq⟩
    · exact h
    have pb := Q.mapMember hw
    have tv : twice Q.B (Q.proj v)=Q.B.zero := (Q.add_eq _ _).symm.trans ((Q.kernel _).mp f4)
    have t := (congrArg Q.proj eq).trans ((Q.kernel _).mp ku)
    rw [Q.add_eq,py] at t
    rcases twoValues tv pb with h | h
    · rw [h,Q.B.zero_add] at t
      exact False.elim ((by decide : (1:Fin 4)≠0) (K.bijective.1 _ _ (t.trans K.origin.symm)))
    · rw [h,pv,K.plus] at t
      exact False.elim ((by decide : (3:Fin 4)≠0) (K.bijective.1 _ _ (t.trans K.origin.symm)))
  obtain ⟨u,hu,eu⟩ := (Q.same v z).mp (pv.trans pz.symm)
  have dz : M y (twice A z) := by
    rcases bothValues (D := D) hab.symm hbc hac hcont with da | dc
    · have h := sub da (sub2 hu)
      rw [← eu,show twice A (A.add v u)=A.add (twice A v) (twice A u) by unfold twice; ac_rfl]
      exact .plus (sub (dbl (A := A) y) (dbl (A := A) v)) h
    · exact dc
  have ca : M z (twice A x) ∨ M z v := bothValues (D := D) hac.symm hbc.symm hab hcont
  have move (db : M z v) : M y z := by
    have zu := diff (cycCl (A := A) z) db .generator eu
    have dc : M x (twice A z) := (Q.kernel _).mpr ((Q.add_eq _ _).trans z2)
    have tu := evenInside (cycCl (A := A) x) nc dc hu zu
    exact eu ▸ CyclicMember.plus (dbl (A := A) y) (sub dz tu)
  by_cases nestedDir : M y z
  · have db : M z v := by
      rcases ca with ca | ca
      · have uy := diff (cycCl (A := A) y) (dbl (A := A) y) nestedDir eu
        exact diff (cycCl (A := A) z) (sub ca (ev u uy hu)) .generator ((A.add_comm _ _).trans eu)
      · exact ca
    exact nested B D hab hac hbc Q K hb hc nestedDir db nb no ev ne f4
  have da : M z (twice A x) := ca.resolve_right (fun h => nestedDir (move h))
  have dc : M x (twice A z) := (Q.kernel _).mpr ((Q.add_eq _ _).trans z2)
  have ba := sub dz (evenInside (cycCl (A := A) x) nc dc (dbl (A := A) x) da)
  exact houtside A S D b a c hab.symm hbc hac (indexOfPair cyc gen ba) no nestedDir hcont

end ZeroInvCyclic2Inside
end AlspachSixReg
