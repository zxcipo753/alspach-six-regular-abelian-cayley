import AlspachSixReg.ZeroInvCyclic2Inside

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace AlspachSixReg.ZeroInvSubcase1a
open ZeroInv ZeroInv.Closure ZeroInvCyclic2Inside
local instance (A : FinAbelianGroup) : Std.Associative A.add := ⟨A.add_assoc⟩
local instance (A : FinAbelianGroup) : Std.Commutative A.add := ⟨A.add_comm⟩

variable {A : FinAbelianGroup} {S : SixRegCayley A}

section Bottom
variable {a : V A} {L : LayerChart A S a} {R : Nat → Fact A S}
  {J : Band A} {k b : Fin 3} {u m g e : V A}

def ExceptTwo (F : Fact A S) (b : Fin 3) (a u m g e : V A) (f : V A → Int) :=
  ∀ x y, ComplementMember A S a x → F.edge b x y → ¬ SameUndirEdge x y u m → ¬ SameUndirEdge x y g e → f x=f y

def Coherent (R : Nat → Fact A S) (b : Fin 3) (a u m g e : V A) :=
  ∀ f h, ExceptTwo (R 0) b a u m g e f → ExceptTwo (R 1) b a u m g e h →
    f u=h u → f m=h m → f g=h g → f e=h e → f u=f m ∧ f g=f e

theorem finishRows (hd : 2≤L.d) (B : ∀ i, Base (R i) k a) (D : Legal L k R J)
    (bk : b≠k) {f} (T : HorizontalTest L R J b f)
    (sp : ∀ i, i<L.d → Spans (R i) b a)
    (one : ∀ i, 0<i → Single J b i) (has : ∀ i, i+1<L.d → ∃ x y, J i b x y)
    (first : ∀ x y, J 0 b x y ↔ (x=u ∧ y=m) ∨ (x=g ∧ y=e))
    (good : Coherent R b a u m g e) : Uniform L f := by
  have tail (j) (lo : 0<j) (hj : j+1<L.d) : Restored J b f j := peel B D bk T one hj (one j lo)
  have row (i) (hi : i≤1) : ExceptTwo (R i) b a u m g e (f i) := by
    intro x y hx edge l r
    apply uncut T (by omega) hx edge
    intro j p q hj _ cut eq
    by_cases z : j=0
    · subst j
      rcases (first _ _).mp cut with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact False.elim (l eq)
      · exact False.elim (r eq)
    exact tail j (by omega) hj cut
  have left := T.bridge (by omega) ((first u m).mpr (.inl ⟨rfl,rfl⟩))
  have right := T.bridge (by omega) ((first g e).mpr (.inr ⟨rfl,rfl⟩))
  have h := good _ _ (row 0 (by decide)) (row 1 (by decide)) left.1 left.2 right.1 right.2
  refine across B D bk T ?_ sp has
  intro j hj x y cut
  by_cases z : j=0
  · subst j
    rcases (first _ _).mp cut with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h.1
    · exact h.2
  exact tail j (by omega) hj cut

theorem finishDuo {c : Fin 3} {v w n z : V A} (hd : 2≤L.d)
    (B : ∀ i, Base (R i) k a) (D : Legal L k R (duo A b c u m v w n z True g e))
    (kb : k≠b) (kc : k≠c) (bc : b≠c)
    (pb : ∀ i, i<L.d → Spans (R i) b a) (pc : ∀ i, i<L.d → Spans (R i) c a)
    (good : Coherent R b a u m g e)
    (j) (jk : j≠k) (f) (T : HorizontalTest L R (duo A b c u m v w n z True g e) j f) :
    Uniform L f := by
  rcases exhaust k b c j kb kc bc with h | rfl | rfl
  · exact False.elim (jk h)
  · refine finishRows hd B D kb.symm T pb ?_ (fun _ _ => ⟨_,_,.inl ⟨rfl,rfl,rfl⟩⟩) ?_ good
    · intro i lo x y p q l r; unfold duo lane at l r; grind
    · intro x y; simp [duo,lane,endpoint,bc]
  · apply simpleRows B D kc.symm T pc
    · intro i x y p q l r; unfold duo lane at l r; grind
    · exact fun _ _ => ⟨_,_,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩

end Bottom

section Marks
variable {a b c t : V A} {r : Nat}

theorem deltaChoice (D : Directions A S) {j k : Fin 3} (jk : j≠k) (t : V A) :
    ∃ e, let d := A.add (sign A e (D.dir k)) (A.neg (D.dir j))
         d ≠ A.zero ∧ d ≠ t ∧ d ≠ A.neg t := by
  let x := D.dir j
  let y := D.dir k
  let p := A.add y (A.neg x)
  let q := A.add (A.neg y) (A.neg x)
  have back (s : V A) : A.add (A.add s (A.neg x)) x=s := by
    rw [A.add_assoc,A.add_left_neg,A.add_zero]
  have p0 : p≠A.zero := fun h => (D.distinct j k jk).1
    ((A.zero_add x).symm.trans ((congrArg (fun w => A.add w x) h.symm).trans (back y)))
  have q0 : q≠A.zero := fun h => (D.distinct j k jk).2
    ((A.zero_add x).symm.trans ((congrArg (fun w => A.add w x) h.symm).trans (back _)))
  have ne : p≠q := by
    intro h
    have e : y=A.neg y := A.add_right_cancel h
    exact noDouble D k (by change A.add y y=_; exact (congrArg (A.add y) e).trans (A.add_right_neg _))
  have op : A.add p q ≠ A.zero := by
    intro h
    apply noDouble D j
    calc
      _ = A.add (A.add p q) (twice A x) := by rw [h,A.zero_add]
      _ = A.add (A.add p x) (A.add q x) := by unfold twice; ac_rfl
      _ = _ := by unfold p q; rw [back,back,A.add_right_neg]
  by_cases good : p≠t ∧ p≠A.neg t
  · exact ⟨false,p0,good⟩
  refine ⟨true,q0,?_⟩
  change q≠t ∧ q≠A.neg t
  have r₁ := A.add_right_neg t
  have r₂ := A.add_left_neg t
  grind

theorem offset {L : LayerChart A S a} (idx : (quotient A a).B.order=2)
    (ob : ¬ CyclicMember A a b) (oc : ¬ CyclicMember A a c)
    (hb : ComplementMember A S a b) (hc : ComplementMember A S a c)
    (P : Period (A := A) (shift L) r)
    (sep : let d := A.add c (A.neg b)
           d≠A.zero ∧ d≠shift L ∧ d≠A.neg (shift L)) :
    ∃ d, 2≤d ∧ d+2≤r ∧ A.add b (multiple A (shift L) d)=c := by
  rcases twoSheet idx ob c with h | ⟨x,hx,e⟩
  · exact False.elim (oc h)
  have m := (L.intersection _).mp ⟨diff (hcl S a) hb hc e,hx⟩
  obtain ⟨d,hd,eq⟩ := repIn P m
  have de : A.add c (A.neg b)=multiple A (shift L) d := by
    rw [eq,← e,A.add_comm b,A.add_assoc,A.add_right_neg,A.add_zero]
  obtain ⟨s₀,s₁,s₂⟩ := sep
  rw [de] at s₀ s₁ s₂
  have nz : d≠0 := by intro h; rw [h] at s₀; exact s₀ rfl
  have no : d≠1 := by intro h; rw [h] at s₁; exact s₁ (A.zero_add _)
  have nl : d+1≠r := by
    intro h
    apply s₂
    apply A.add_right_cancel (x := shift L)
    rw [A.add_left_neg]
    change multiple A (shift L) (d+1)=_
    rw [h,P.close]
  exact ⟨d,by omega,by omega,(congrArg (A.add b) eq).trans e⟩

structure Marks (r d g p : Nat) : Prop where
  g_lt : g<r
  p_lt : p<r
  order : (0<g ∧ g<d ∧ d<p) ∨ (0<p ∧ p<d ∧ d<g)

theorem marks (P : Period (A := A) t r) (hr : 9≤r) {d} (lo : 2≤d) (hi : d+2≤r)
    (x y : V A) (z : V A → V A) :
    ∃ g p, Marks r d g p ∧ multiple A t p≠x ∧ multiple A t p≠y ∧
      multiple A t p≠z (multiple A t g) := by
  classical
  let X := multiple A t
  let code (w : V A) := if h : ∃ i, i<r ∧ X i=w then Classical.choose h else r
  have read (i) (h : i<r) : code (X i)=i := by
    have w : ∃ j, j<r ∧ X j=X i := ⟨i,h,rfl⟩
    unfold code
    rw [dite_eq_left w]
    exact modIn P (Classical.choose_spec w).1 h (Classical.choose_spec w).2
  obtain ⟨g,p,hg,hp,h,o,_⟩ := choose_opposite_marks hr lo hi
    (fun g => [code x,code y,code (z (X g))]) (fun _ => Nat.le_refl 3)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  exact ⟨g,p,⟨hg,hp,o⟩,
    fun e => h (.inl ((read p hp).symm.trans (congrArg code e))),
    fun e => h (.inr (.inl ((read p hp).symm.trans (congrArg code e)))),
    fun e => h (.inr (.inr ((read p hp).symm.trans (congrArg code e))))⟩

/-- Opposite cyclic orders. Each gap contains no further cut. -/
theorem capIntervals (X Y : Nat → Int) {d g p} (M : Marks r d g p) (hd : d<r)
    (xr : X r=X 0) (yr : Y r=Y 0)
    (x : ∀ i, i<r → i≠0 → i≠g → i≠p → X i=X (i+1))
    (y : ∀ i, i<r → i≠d → i≠g → i≠p → Y i=Y (i+1))
    (p₁ : X p=Y p) (g₁ : X g=Y g) (d₁ : X 0=Y d)
    (p₂ : X (p+1)=Y (p+1)) (g₂ : X (g+1)=Y (g+1)) (d₂ : X 1=Y (d+1)) :
    ∀ i, i<r → X i=X 0 ∧ Y i=X 0 := by
  obtain ⟨hg,hp,o⟩ := M
  have gaps (u v : Nat) (hu : 0<u) (uv : u<d) (dv : d<v) (vr : v<r)
      (e : (u=g ∧ v=p) ∨ (u=p ∧ v=g)) :
      X 1=X u ∧ X (u+1)=X v ∧ X (v+1)=X 0 ∧
      Y (u+1)=Y d ∧ Y (d+1)=Y v ∧ Y (v+1)=Y u := by
    refine ⟨interval X (by omega) ?_,interval X (by omega) ?_,?_,
      interval Y (by omega) ?_,interval Y (by omega) ?_,?_⟩
    · intro i l t; apply x <;> omega
    · intro i l t; apply x <;> omega
    · exact (interval X (show v+1≤r by omega) (by intro i l t; apply x <;> omega)).trans xr
    · intro i l t; apply y <;> omega
    · intro i l t; apply y <;> omega
    · exact (interval Y (show v+1≤r by omega) (by intro i l t; apply y <;> omega)).trans
        (yr.trans (interval Y (Nat.zero_le u) (by intro i l t; apply y <;> omega)))
  have atMarks : X 0=X 1 ∧ X g=X (g+1) ∧ X p=X (p+1) ∧
      Y d=Y (d+1) ∧ Y g=Y (g+1) ∧ Y p=Y (p+1) := by
    rcases o with ⟨a₁,a₂,a₃⟩ | ⟨a₁,a₂,a₃⟩
    · have h := gaps g p a₁ a₂ a₃ hp (.inl ⟨rfl,rfl⟩); omega
    · have h := gaps p g a₁ a₂ a₃ hg (.inr ⟨rfl,rfl⟩); omega
  have allX (i) (hi : i<r) : X 0=X i :=
    interval X (Nat.zero_le i) (by
      intro n _ hn
      by_cases a : n=0
      · subst n; exact atMarks.1
      by_cases b : n=g
      · subst n; exact atMarks.2.1
      by_cases c : n=p
      · subst n; exact atMarks.2.2.1
      exact x n (by omega) a b c)
  have allY (i) (hi : i<r) : Y 0=Y i :=
    interval Y (Nat.zero_le i) (by
      intro n _ hn
      by_cases a : n=d
      · subst n; exact atMarks.2.2.2.1
      by_cases b : n=g
      · subst n; exact atMarks.2.2.2.2.1
      by_cases c : n=p
      · subst n; exact atMarks.2.2.2.2.2
      exact y n (by omega) a b c)
  exact fun i hi => ⟨(allX i hi).symm,(allY i hi).symm.trans ((allY d hd).trans d₁.symm)⟩

theorem caps {L : LayerChart A S a} (idx : (quotient A a).B.order=2)
    (ob : ¬ CyclicMember A a b) (hb : ComplementMember A S a b)
    (P : Period (A := A) (shift L) r) {d g p} (M : Marks r d g p) (hd : d<r)
    (F : V A → Int) :
    let X := multiple A (shift L)
    let Y i := A.add b (X i)
    F (X p)=F (Y p) → F (X g)=F (Y g) → F A.zero=F (Y d) →
    F (A.add (X p) (shift L))=F (A.add (Y p) (shift L)) →
    F (A.add (X g) (shift L))=F (A.add (Y g) (shift L)) →
    F (A.add A.zero (shift L))=F (A.add (Y d) (shift L)) →
    (∀ x, ComplementMember A S a x → x≠X p → x≠X g → x≠A.zero →
      x≠Y p → x≠Y g → x≠Y d → F x=F (A.add x (shift L))) →
    ∀ x, ComplementMember A S a x → F x=F A.zero := by
  let X := multiple A (shift L)
  let Y i := A.add b (X i)
  dsimp only
  intro fp fg fd ep eg ed free x hx
  have apart (i j) : X i≠Y j := outsidePlus ob (tm (L := L) i).2 (tm (L := L) j).2
  have lift (i j) (hi : i<r) (hj : j<r) (ne : i≠j) : X i≠X j :=
    fun e => ne (modIn P hi hj e)
  have stepX (i) (hi : i<r) (z : i≠0) (ng : i≠g) (np : i≠p) : F (X i)=F (X (i+1)) :=
    free _ (tm (L := L) i).1 (lift i p hi M.p_lt np) (lift i g hi M.g_lt ng)
      (lift i 0 hi P.pos z) (apart i p) (apart i g) (apart i d)
  have next (i) : Y (i+1)=A.add (Y i) (shift L) := (line (A := A) b (shift L) i).symm
  have stepY (i) (hi : i<r) (z : i≠d) (ng : i≠g) (np : i≠p) : F (Y i)=F (Y (i+1)) := by
    rw [next]
    exact free _ ((hcl S a).plus hb (tm (L := L) i).1) (apart p i).symm (apart g i).symm
      (apart 0 i).symm (fun e => lift i p hi M.p_lt np (A.add_left_cancel e))
      (fun e => lift i g hi M.g_lt ng (A.add_left_cancel e))
      (fun e => lift i d hi hd z (A.add_left_cancel e))
  have h := capIntervals (fun i => F (X i)) (fun i => F (Y i)) M hd
    (congrArg F P.close) (congrArg F (closeLine P b)) stepX stepY fp fg fd
    (ep.trans (congrArg F (next p)).symm) (eg.trans (congrArg F (next g)).symm)
    (ed.trans (congrArg F (next d)).symm)
  obtain ⟨i,hi,w | w⟩ := twoGrid idx ob hb P hx
  · rw [← w]; exact (h i hi).1
  · rw [← w]; exact (h i hi).2

end Marks

section Separation
variable {a b c : Fin 3}

theorem avoidForward (D : Directions A S) (i : Fin 3) {x p}
    (ne : x≠p) : ¬ SameUndirEdge x (A.add x (D.dir i)) p (A.add p (D.dir i)) := by
  rintro (⟨e,_⟩ | ⟨e,h⟩)
  · exact ne e
  · exact stepLong (A := A) _ (noDouble D i) p (by rw [← e]; exact h)

theorem separatedValues (F G : Nat → Int) {q l h k : Nat}
    (cut : (0<h ∧ h<l ∧ l<k ∧ k<q) ∨ (0<k ∧ k<l ∧ l<h ∧ h<q))
    (_wrap : F q=F 0) (wrap' : G q=G 0)
    (lo : ∀ i, 0<i → i<q → i≠l → i≠h → i≠k → F i=F (i+1))
    (hi : ∀ i, 0<i → i<q → i≠l → G i=G (i+1))
    (link : F h=F k)
    (a₀ : F 0=G 0) (a₁ : F 1=G 1) (b₀ : F l=G l) (b₁ : F (l+1)=G (l+1)) :
    F 0=F 1 ∧ F l=F (l+1) := by
  have one := interval G (show 1≤l by omega) (by intro i x y; apply hi <;> omega)
  have two := interval G (show l+1≤q by omega) (by intro i x y; apply hi <;> omega)
  have walk (u v) (x : 0<u) (y : u<l) (z : l<v) (t : v<q)
      (o : (u=h ∧ v=k) ∨ (u=k ∧ v=h)) : F 1=F (l+1) := by
    have p := interval F (show 1≤u by omega) (by intro i r s; apply lo <;> omega)
    have q' := interval F (show l+1≤v by omega) (by intro i r s; apply lo <;> omega)
    rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  rcases cut with ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩
  · have e := walk h k u v w z (.inl ⟨rfl,rfl⟩); omega
  · have e := walk k h u v w z (.inr ⟨rfl,rfl⟩); omega

noncomputable def bottomRow (D : Directions A S) (bc : b≠c) (o : V A) (i : Nat) :=
  if i=0 then faceAt D bc o else initial D

def GoodSquare (D : Directions A S) (a : Fin 3) (bc : b≠c) (p g : V A) :=
  ∃ o, ComplementMember A S (D.dir a) o ∧ o≠A.zero ∧ A.add o (D.dir b)≠A.zero ∧
    (p≠o ∧ p≠A.add o (D.dir c)) ∧ (g≠o ∧ g≠A.add o (D.dir c)) ∧
    Coherent (bottomRow D bc o) b (D.dir a) p (A.add p (D.dir b)) g (A.add g (D.dir b))

theorem orderedSquare (D : Directions A S) (ab : a≠b) (bc : b≠c)
    {n l step : Nat} {p g : V A}
    (P : Period (A := A) (D.dir b) (2*n)) (hr : 9≤n)
    (hp : CyclicMember A (D.dir b) p)
    (e : A.add p (multiple A (D.dir b) l)=g) (lo : 2≤l) (hi : l≤n)
    (sc : multiple A (D.dir b) step=D.dir c)
    (ss : ∃ m, 3≤m ∧ m<n ∧ (step=m ∨ step=2*n-m)) : GoodSquare D a bc p g := by
  let y := D.dir b
  let z := D.dir c
  let X (i : Nat) := A.add p (multiple A y i)
  have inj {i j : Nat} (a₁ : i<2*n) (a₂ : j<2*n) (h : X i=X j) : i=j :=
    modIn P a₁ a₂ (A.add_left_cancel h)
  have init : X 0=p := A.add_zero _
  have end' : X l=g := e
  have alongX (i) : X (i+1)=A.add (X i) y := (line (A := A) p y i).symm
  have red (i) : X (i%(2*n))=X i := congrArg (A.add p) (P.reduce i)
  have wrap : X (2*n)=X 0 := closeLine P p
  obtain ⟨f,hf,ef⟩ := repIn P (CyclicMember.plus (.minus hp) (.minus .generator))
  have start : X f=A.neg y := by
    change A.add p (multiple A (D.dir b) f)=_
    rw [ef,← A.add_assoc,A.add_right_neg,A.zero_add]
  have next : X ((f+1)%(2*n))=A.zero := by rw [red,alongX,start,A.add_left_neg]
  obtain ⟨m,ml,mh,ms⟩ := ss
  obtain ⟨h,hh,hf',hf'',cut⟩ := separating_square_origin hr lo hi ml mh ms hf
  let k := (h+step)%(2*n)
  change (0<h ∧ h<l ∧ l<k ∧ k<2*n) ∨ (0<k ∧ k<l ∧ l<h ∧ h<2*n) at cut
  have move : X k=A.add (X h) z := by
    unfold k
    rw [red]
    change A.add p (multiple A (D.dir b) (h+step))=_
    rw [multAdd,sc,← A.add_assoc] <;> rfl
  have home (i) : ComplementMember A S (D.dir a) (X i) :=
    incl (hcl S _) (horiz D ab.symm) (.plus hp (inMult (A := A) _ _))
  have neq {i j} (ib : i<2*n) (jb : j<2*n) (ne : i≠j) : X i≠X j :=
    fun e => ne (inj ib jb e)
  have good (i) (eq : i=0 ∨ i=l) : X i≠X h ∧ X i≠A.add (X h) z := by
    rw [← move]
    exact ⟨neq (by omega) hh (by omega),neq (by omega) (by omega) (by omega)⟩
  have gp := good 0 (.inl rfl)
  have gg := good l (.inr rfl)
  rw [init] at gp
  rw [end'] at gg
  refine ⟨X h,home h,fun t => hf'' (inj hh (Nat.mod_lt _ P.pos) (t.trans next.symm)),
    fun t => hf' (inj hh hf (A.add_right_cancel (t.trans
      (show A.add (X f) y=A.zero by rw [start,A.add_left_neg]).symm))),gp,gg,?_⟩
  intro F G low high fp fm fg fe
  change ExceptTwo (faceAt D bc (X h)) b _ _ _ _ _ F at low
  change ExceptTwo (initial D) b _ _ _ _ _ G at high
  have off {i} (ib : i<2*n) (ip : 0<i) (ig : i≠l) :
      ¬ SameUndirEdge (X i) (A.add (X i) y) p (A.add p y) ∧
      ¬ SameUndirEdge (X i) (A.add (X i) y) g (A.add g y) :=
    ⟨avoidForward D b (fun e => neq ib P.pos (by omega) (e.trans init.symm)),
     avoidForward D b (fun e => neq ib (by omega) ig (e.trans end'.symm))⟩
  have edge (x) : ¬ SameUndirEdge (X h) (X k) x (A.add x y) := by
    intro hit
    have otherE : (initial D).edge c (X h) (X k) := .inl move.symm
    apply bc
    refine (initial D).unique ?_ otherE
    rcases hit with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
    · exact .inl ((congrArg (fun v => A.add v y) e₁).trans e₂.symm)
    · exact .inr ((congrArg (fun v => A.add v y) e₂).trans e₁.symm)
  have link := low _ _ (home h) (moved D bc move.symm (.inl rfl)) (edge p) (edge g)
  have first : X 1=A.add p y := (alongX 0).trans (congrArg (fun w => A.add w y) init)
  have last : X (l+1)=A.add g y := by rw [alongX,end']
  have eq := separatedValues (fun i => F (X i)) (fun i => G (X i)) cut
    (congrArg F wrap) (congrArg G wrap)
    (by
      intro i ip ib ig ih ik
      rw [alongX]
      exact low _ _ (home i) (original D bc rfl ⟨neq ib hh ih,fun t =>
        neq ib (by omega) ik (t.trans move.symm)⟩) (off ib ip ig).1 (off ib ip ig).2)
    (by
      intro i ip ib ig
      rw [alongX]
      exact high _ _ (home i) (.inl rfl) (off ib ip ig).1 (off ib ip ig).2)
    link (by rw [init]; exact fp) (by rw [first]; exact fm)
    (by rw [end']; exact fg) (by rw [last]; exact fe)
  simpa only [init,first,end',last] using eq

theorem goodSquare (D : Directions A S) (ab : a≠b) (bc : b≠c)
    (cy : CyclicMember A (D.dir b) (D.dir c)) (out : ¬ CyclicMember A (D.dir a) (D.dir b))
    (oc : ¬ CyclicMember A (D.dir a) (D.dir c))
    (idx : (quotient A (D.dir a)).B.order=2)
    {q} (P : Period (A := A) (D.dir b) q) (big : 16<q)
    {p g} (hp : CyclicMember A (D.dir b) p) (hg : CyclicMember A (D.dir b) g)
    (kp : CyclicMember A (D.dir a) p) (kg : CyclicMember A (D.dir a) g) (pg : p≠g) :
    GoodSquare D a bc p g := by
  let y := D.dir b
  have db := doubleIn idx y
  have outside : ¬ CyclicMember A (twice A y) y := fun h => out (sub db h)
  have ev := evenOf outside (k := q) (by rw [P.close]; exact .zero)
  obtain ⟨n,eq⟩ : ∃ n, q=2*n := ⟨q/2,by omega⟩
  subst q
  have hr : 9≤n := by omega
  obtain ⟨s,hs,es⟩ := repIn P cy
  have s1 : s≠1 := by
    intro e; rw [e] at es
    exact (D.distinct b c bc).1 ((A.zero_add _).symm.trans es)
  have s2 : s≠2*n-1 := by
    intro e
    have z : A.add (D.dir c) y=A.zero := by
      rw [← es]; change multiple A (D.dir b) (s+1)=_
      rw [show s+1=2*n by omega,P.close]
    exact (D.distinct b c bc).2 (A.add_left_cancel (z.trans (A.add_right_neg _).symm))
  have odd : s%2≠0 := by
    intro h
    apply oc
    rw [← es,show s=2*(s/2) by omega]
    exact sub db (doubleEven (A := A) _ _)
  have mid : s≠n := by
    intro h
    apply noDouble D c
    rw [twice,← es,← multAdd,show s+s=2*n by omega,P.close]
  have step : ∃ m, 3≤m ∧ m<n ∧ (s=m ∨ s=2*n-m) := by
    by_cases e : s<n
    · exact ⟨s,by omega,e,.inl rfl⟩
    · exact ⟨2*n-s,by omega,by omega,.inr (by omega)⟩
  obtain ⟨l,hl,el⟩ := repIn P (CyclicMember.plus (.minus hp) hg)
  have ep : A.add p (multiple A y l)=g := by
    rw [el,← A.add_assoc,A.add_right_neg,A.zero_add]
  have nz : l≠0 := by
    intro e; rw [e] at ep; exact pg ((A.add_zero _).symm.trans ep)
  have evenL := evenOf outside (k := l) (evenInside (cycCl (A := A) _) out db
    (el.symm ▸ CyclicMember.plus (.minus kp) kg) (inMult (A := A) _ _))
  by_cases short : l≤n
  · exact orderedSquare D ab bc P hr hp ep (by omega) short es step
  have rev : A.add g (multiple A y (2*n-l))=p := by
    rw [← ep,A.add_assoc,← multAdd,show l+(2*n-l)=2*n by omega,P.close,A.add_zero]
  obtain ⟨o,ho,s₀,s₁,go,po,h⟩ := orderedSquare D ab bc P hr hg rev (by omega) (by omega) es step
  refine ⟨o,ho,s₀,s₁,po,go,?_⟩
  intro f g' l₀ l₁ p₁ p₂ g₁ g₂
  exact (h f g' (fun x y hx e l r => l₀ x y hx e r l)
    (fun x y hx e l r => l₁ x y hx e r l) g₁ g₂ p₁ p₂).symm

end Separation


section Outside
variable {a b c : Fin 3}

theorem cross (B : ZeroInvBaselines) (D : Directions A S) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (idx : (quotient A (D.dir a)).B.order=2)
    (ob : ¬ CyclicMember A (D.dir a) (D.dir b)) (oc : ¬ CyclicMember A (D.dir a) (D.dir c))
    (cont : ∀ i, ∃ j, j≠i ∧ CyclicMember A (D.dir i) (twice A (D.dir j)))
    (fail : ¬ HasThreeHamiltonDecomp A S) :
    CyclicMember A (D.dir b) (twice A (D.dir c)) ∧
    ¬ CyclicMember A (D.dir b) (twice A (D.dir a)) := by
  have no : ¬ CyclicMember A (D.dir b) (twice A (D.dir a)) := by
    intro h
    have nc : ¬ CyclicGroup A := fun z => fail (B.circulants A S z)
    have i := indexOfPair nc (genTwo idx ob) h
    exact fail (B.indexTwo A S D b ⟨i,genTwo idx oc _ (hcl S _) (horiz D ab) (horiz D bc.symm)⟩)
  exact ⟨(bothValues (D := D) ab.symm bc ac cont).resolve_left no,no⟩

theorem proper (D : Directions A S) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (h : CyclicMember A (D.dir b) (twice A (D.dir c)))
    (no : ¬ CyclicMember A (D.dir b) (twice A (D.dir a)))
    (L : LayerChart A S (D.dir a)) : 2≤L.d := by
  apply L.proper
  intro hit
  obtain ⟨u,v,hu,hv,e⟩ := spanTwo D ab ac bc hit
  apply no
  rw [← e,show twice A (A.add u v)=A.add (twice A u) (twice A v) by unfold twice; ac_rfl]
  exact .plus (.plus hu hu) (sub h (sub2 hv))

theorem marksNe {r d g p} {t : V A} (P : Period (A := A) t r)
    (M : Marks r d g p) (hd : d<r) :
    let X := multiple A t
    X p≠A.zero ∧ X g≠A.zero ∧ X p≠X g ∧ X p≠X d ∧ X g≠X d := by
  obtain ⟨hg,hp,ord⟩ := M
  exact ⟨fun e => (show p≠0 by omega) (modIn P hp P.pos e),
    fun e => (show g≠0 by omega) (modIn P hg P.pos e),
    fun e => (show p≠g by omega) (modIn P hp hg e),
    fun e => (show p≠d by omega) (modIn P hp hd e),
    fun e => (show g≠d by omega) (modIn P hg hd e)⟩

theorem outsideAdd {x y z : V A} (oy : ¬ CyclicMember A x y) (hz : CyclicMember A x z) :
    ¬ CyclicMember A x (A.add z y) :=
  fun e => oy (diff (cycCl (A := A) x) hz e rfl)

theorem different {x y z : V A} (h : CyclicMember A x y) (n : ¬ CyclicMember A x z) :
    y≠z := fun e => n (e ▸ h)

theorem cyclicLayers (B : ZeroInvBaselines) (D : Directions A S) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    {x} (ea : D.dir a=x) (L : LayerChart A S x) (hd : 2≤L.d) (ev : L.d%2=0)
    (idx : (quotient A x).B.order=2)
    (ob : ¬ CyclicMember A x (D.dir b)) (oc : ¬ CyclicMember A x (D.dir c))
    (cy : CyclicMember A (D.dir b) (D.dir c)) (cz : CyclicMember A (D.dir c) (D.dir b))
    {r} (P : Period (A := A) (shift L) r) (hr : 9≤r)
    {d} (dl : 2≤d) (du : d+2≤r) (delta : A.add (D.dir b) (multiple A (shift L) d)=D.dir c) :
    HasThreeHamiltonDecomp A S := by
  classical
  subst x
  let y := D.dir b
  let z := D.dir c
  obtain ⟨q,Q⟩ := periodExists (A := A) y
  by_cases small : q≤16
  · apply B.smallQuartic A S _ (D.named a) (noDouble D a)
    refine ⟨fun i => multiple A y i.val,fun x hx => ?_⟩
    obtain ⟨i,hi,eq⟩ := repIn Q (whole D ab ac bc cy hx)
    exact ⟨⟨i,by omega⟩,eq⟩
  let X := multiple A (shift L)
  obtain ⟨j,i,M,bb,cc,_⟩ := marks P hr dl du (A.neg (twice A y))
    (A.add (A.neg z) (A.neg y)) (fun _ => A.zero)
  let p := X i
  let g := X j
  let m := A.add p y
  let v := A.add m y
  let e := A.add g y
  obtain ⟨p0,g0,pg,pd,gd⟩ := marksNe P M (by omega)
  obtain ⟨hp,kp⟩ := tm (L := L) i
  obtain ⟨hg,kg⟩ := tm (L := L) j
  obtain ⟨o,ho,o₀,o₁,po,go,coh⟩ := goodSquare D ab bc cy ob oc idx Q (by omega)
    (whole D ab ac bc cy hp) (whole D ab ac bc cy hg) kp kg pg
  have cl := hcl S (D.dir a)
  have hy := horiz D ab.symm
  have hz := horiz D ac.symm
  have hm := cl.plus hp hy
  have hv := cl.plus hm hy
  have he := cl.plus hg hy
  have om : ¬ CyclicMember A (D.dir a) m := outsideAdd ob kp
  have oe : ¬ CyclicMember A (D.dir a) e := outsideAdd ob kg
  have oz : ¬ CyclicMember A (D.dir a) (A.neg z) := fun t =>
    oc (by simpa only [A.neg_neg] using CyclicMember.minus t)
  have kv : CyclicMember A (D.dir a) v := by
    unfold v m; rw [A.add_assoc]; exact .plus kp (doubleIn idx y)
  have pv : p≠v := fun h => stepLong (A := A) _ (noDouble D b) p h.symm
  have v0 : v≠A.zero := by
    intro h
    apply bb
    apply A.add_right_cancel (x := twice A y)
    rw [A.add_left_neg,twice,← A.add_assoc]
    exact h
  have mz : m≠z := fun h => pd (A.add_left_cancel ((A.add_comm y p).trans (h.trans delta.symm)))
  have ez : e≠z := fun h => gd (A.add_left_cancel ((A.add_comm y g).trans (h.trans delta.symm)))
  have mn : m≠A.neg z := fun h => cc ((translate_eq A p y (A.neg z)).mp h)
  have zn : z≠A.neg z := fun h => noDouble D c ((congrArg (A.add z) h).trans (A.add_right_neg _))
  have me : m≠e := fun h => pg (A.add_right_cancel h)
  have mem0 : CyclicMember A (D.dir a) A.zero := .zero
  have dis : [p,m,v,z,A.zero,A.neg z].Nodup := by
    have h₁ : p≠m := different kp om
    have h₂ : p≠z := different kp oc
    have h₃ : p≠A.neg z := different kp oz
    have h₄ := different kv om
    have h₅ := different mem0 om
    have h₆ : v≠z := different kv oc
    have h₇ := different kv oz
    have h₈ : A.zero≠z := different mem0 oc
    have h₉ := different mem0 oz
    change p≠A.zero at p0
    simp
    grind
  have clear : Clear (A := A) p m z A.zero g e :=
    ⟨different kg oe,pg.symm,different kg om,different kg oc,g0,
      (different kp oe).symm,me.symm,ez,(different mem0 oe).symm⟩
  let R := bottomRow D bc o
  let J := duo A b c p m v z A.zero (A.neg z) True g e
  have base (i) : Base (R i) a (D.dir a) := by
    unfold R bottomRow
    split
    · exact paintBase D ab ac bc o
    · exact fun _ _ => Iff.rfl
  have legal : Legal L a R J := by
    apply duoLegal ab.symm ac.symm dis (fun _ => clear) ⟨hp,hm,hv,hz,.zero,cl.minus hz⟩
    · intro i _
      unfold R bottomRow
      split
      · exact ⟨original D bc rfl po,by intro h; omega⟩
      · exact ⟨.inl rfl,fun _ => .inr rfl⟩
    · intro i _
      unfold R bottomRow
      split
      · exact ⟨((faceAt D bc o).regular c).symm
          (other D bc (A.zero_add _) ⟨o₀.symm,o₁.symm⟩),by intro h; omega⟩
      · exact ⟨.inr (A.zero_add _),fun _ => .inl (A.add_left_neg _)⟩
    · exact fun _ => ⟨hg,he,original D bc rfl go,.inl rfl⟩
  have spanB (i) (_ : i<L.d) : Spans (R i) b (D.dir a) := by
    unfold R bottomRow; split
    · exact painted D ab ac bc ho (.plus cy cy)
    · exact plain D ab ac bc cy
  have spanC (i) (_ : i<L.d) : Spans (R i) c (D.dir a) := by
    unfold R bottomRow; split
    · exact paintedOther D ab ac bc ho (.plus cz cz)
    · exact plain D ac ab bc.symm cz
  refine complete L hd base legal ?_ (finishDuo hd base legal ab ac bc spanB spanC coh)
  intro f T
  apply duoEven hd ev T dis (fun _ => clear) ⟨hp,hm,hv,hz,.zero,cl.minus hz⟩ (fun _ => ⟨hg,he⟩)
  intro F l₁ l₂ l₃ u₁ u₂ u₃ free
  have h := caps idx ob hy P M (by omega) F
  dsimp only at h
  rw [delta,show A.add (D.dir b) (multiple A (shift L) i)=m from A.add_comm _ _,
    show A.add (D.dir b) (multiple A (shift L) j)=e from A.add_comm _ _] at h
  exact h l₁ (l₃ trivial) l₂.symm u₁ (u₃ trivial) u₂.symm
    (fun x hx xp xg x0 xm xe xz => free x hx xp xm xz x0 (fun _ => ⟨xg,xe⟩))

end Outside


theorem resolve_subcase_1a (B : ZeroInvBaselines)
    (A : FinAbelianGroup) (S : SixRegCayley A) (D : Directions A S) (a b c : Fin 3)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (idx : (quotient A (D.dir a)).B.order=2)
    (ob : ¬ CyclicMember A (D.dir a) (D.dir b)) (oc : ¬ CyclicMember A (D.dir a) (D.dir c))
    (cont : ∀ i, ∃ j, j≠i ∧ CyclicMember A (D.dir i) (twice A (D.dir j)))
    (cy : CyclicMember A (D.dir b) (D.dir c)) (cz : CyclicMember A (D.dir c) (D.dir b)) :
    HasThreeHamiltonDecomp A S := by
  classical
  apply Classical.byContradiction
  intro fail
  have nc : ¬ CyclicGroup A := fun h => fail (B.circulants A S h)
  obtain ⟨h,no⟩ := cross B D ab ac bc idx ob oc cont fail
  obtain ⟨L⟩ := layersExist A S (D.dir a)
  have hd := proper D ab ac bc h no L
  have db := doubleIn idx (D.dir b)
  have gen := genTwo idx ob
  have ht := evenInside (cycCl (A := A) _) ob db (inMult (A := A) (D.dir a) L.d)
    (whole D ab ac bc cy (shift_in L))
  have ev := evenOf (evenGen nc gen db) (k := L.d) (sub (evenRel nc gen db) ht)
  obtain ⟨r,P⟩ := periodExists (A := A) (shift L)
  have hr := wideTwo B D ab idx ob P fail
  obtain ⟨e,sep⟩ := deltaChoice D bc (shift L)
  obtain ⟨E,ea,eb,ec⟩ := chooseSigns D ab ac bc false e
  change E.dir b=D.dir b at eb
  have sig := signIn A e (D.dir c)
  have b' : ¬ CyclicMember A (D.dir a) (E.dir b) := by rw [eb]; exact ob
  have c' : ¬ CyclicMember A (D.dir a) (E.dir c) := by
    rw [ec]; exact fun m => oc (sub m sig.2)
  have cy' : CyclicMember A (E.dir b) (E.dir c) := by rw [eb,ec]; exact sub cy sig.1
  have cz' : CyclicMember A (E.dir c) (E.dir b) := by rw [eb,ec]; exact sub sig.2 cz
  obtain ⟨d,dl,du,eq⟩ := offset idx b' c' (by rw [eb]; exact horiz D ab.symm)
    (by rw [ec]; exact incl (hcl S _) (horiz D ac.symm) sig.1) P (by rw [eb,ec]; exact sep)
  exact fail (cyclicLayers B E ab ac bc ea L hd ev idx b' c' cy' cz' P hr dl du eq)


theorem resolve_cyclic2_outside_of_1b
    (B : ZeroInvBaselines)
    (h1b : ∀ (A : FinAbelianGroup) (S : SixRegCayley A)
      (D : ZeroInv.Directions A S) (a b c : Fin 3),
      a ≠ b → a ≠ c → b ≠ c →
      (ZeroInv.quotient A (D.dir a)).B.order = 2 →
      ¬ ZeroInv.CyclicMember A (D.dir a) (D.dir b) →
      ¬ ZeroInv.CyclicMember A (D.dir a) (D.dir c) →
      (∀ i, ∃ j, j ≠ i ∧ ZeroInv.CyclicMember A (D.dir i) (A.add (D.dir j) (D.dir j))) →
      ¬ ZeroInv.CyclicMember A (D.dir b) (D.dir c) →
      ¬ ZeroInv.CyclicMember A (D.dir c) (D.dir b) →
      HasThreeHamiltonDecomp A S)
    (A : FinAbelianGroup) (S : SixRegCayley A)
    (D : ZeroInv.Directions A S) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hord : (ZeroInv.quotient A (D.dir a)).B.order = 2)
    (hb_out : ¬ ZeroInv.CyclicMember A (D.dir a) (D.dir b))
    (hc_out : ¬ ZeroInv.CyclicMember A (D.dir a) (D.dir c))
    (hcont : ∀ i, ∃ j, j ≠ i ∧ ZeroInv.CyclicMember A (D.dir i) (A.add (D.dir j) (D.dir j))) :
    HasThreeHamiltonDecomp A S := by
  classical
  apply Classical.byContradiction
  intro fail
  have right := (cross B D hab hac hbc hord hb_out hc_out hcont fail).1
  have left := (cross B D hac hab hbc.symm hord hc_out hb_out hcont fail).1
  have back {x y} (out : ¬ CyclicMember A (D.dir a) y) (xy : CyclicMember A x y)
      (db : CyclicMember A y (twice A x)) : CyclicMember A y x := by
    rcases splitEven xy with h | ⟨u,hu,eq⟩
    · exact False.elim (out (sub (doubleIn hord x) h))
    · exact diff (cycCl (A := A) _) (sub db hu) .generator eq
  apply fail
  by_cases one : CyclicMember A (D.dir b) (D.dir c)
  · exact resolve_subcase_1a B A S D a b c hab hac hbc hord hb_out hc_out hcont one
      (back hc_out one left)
  have two : ¬ CyclicMember A (D.dir c) (D.dir b) := fun h => one (back hb_out h right)
  exact h1b A S D a b c hab hac hbc hord hb_out hc_out hcont one two

end AlspachSixReg.ZeroInvSubcase1a
