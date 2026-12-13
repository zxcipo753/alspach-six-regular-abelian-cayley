import AlspachSixReg.ZeroInvSubcase1a

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace AlspachSixReg.ZeroInvSubcase1b
open ZeroInv ZeroInv.Closure ZeroInvCyclic2Inside ZeroInvSubcase1a

local instance (A : FinAbelianGroup) : Std.Associative A.add := ⟨A.add_assoc⟩
local instance (A : FinAbelianGroup) : Std.Commutative A.add := ⟨A.add_comm⟩

variable {A : FinAbelianGroup} {S : SixRegCayley A}

-- Sum the change of a component indicator over one coset, as in Section 4.

private theorem sumPerm {L R : List Int} (h : L.Perm R) : L.sum = R.sum := by
  simp only [List.sum_eq_foldr]
  exact h.foldr_eq' (fun a _ b _ c => Int.add_left_comm b a c) 0

private theorem flux {I : Type} (d : V A)
    (label : V A → I) (keep : ∀ x, label (A.add x d) = label x)
    (f : V A → Int) (r : I) (cuts : List (V A)) (nd : cuts.Nodup)
    (loc : ∀ x ∈ cuts, label x = r)
    (rest : ∀ x, label x = r → x ∉ cuts → f (A.add x d) = f x) :
    (cuts.map (fun x => f (A.add x d) - f x)).sum = 0 := by
  classical
  let L := List.finRange A.order
  let T x := A.add x d
  let w (x : V A) := if label x = r then f x else 0
  let g x := w (T x) - w x
  have perm : (L.map T).Perm L := by
    apply (List.perm_ext_iff_of_nodup
      (List.Pairwise.map T (fun _ _ h e => h (A.add_right_cancel e)) (List.nodup_finRange _))
      (List.nodup_finRange _)).mpr
    intro x
    refine ⟨fun _ => List.mem_finRange _, fun _ => List.mem_map.mpr ⟨A.add x (A.neg d),
      List.mem_finRange _, ?_⟩⟩
    dsimp [T]
    rw [A.add_assoc, A.add_left_neg, A.add_zero]
  have sumDiff (xs : List (V A)) : (xs.map g).sum =
      ((xs.map T).map w).sum - (xs.map w).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      dsimp only [g]
      omega
  have total : (L.map g).sum = 0 := by
    rw [sumDiff, sumPerm (perm.map w)]
    omega
  let tail := L.filter (fun x => decide (x ∉ cuts))
  have dis (x : V A) : x ∈ tail ↔ x ∉ cuts := by simp [tail, L]
  have per : (cuts ++ tail).Perm L := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨nd,
      (List.nodup_finRange _).filter _, fun x hx y hy e => (dis _).mp hy (e ▸ hx)⟩)
      (List.nodup_finRange _)).mpr
    intro x
    rw [List.mem_append, dis]
    exact ⟨fun _ => List.mem_finRange _, fun _ => Classical.em _⟩
  have z (x) (hx : x ∈ tail) : g x = 0 := by
    have ho := (dis x).mp hx
    by_cases c : label x = r
    · simp [g, w, T, keep, c, rest x c ho]
    · simp [g, w, T, keep, c]
  have zeros (xs : List (V A)) (hz : ∀ x ∈ xs, g x = 0) : (xs.map g).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, hz x (List.mem_cons_self ..),
        ih (fun v hv => hz v (List.mem_cons_of_mem x hv)), Int.zero_add]
  have e := (sumPerm (per.map g)).trans total
  rw [List.map_append, List.sum_append_int, zeros tail z, Int.add_zero] at e
  have m : cuts.map (fun x => f (A.add x d) - f x) = cuts.map g :=
    List.map_congr_left (fun x hx => by simp [g, w, T, keep, loc x hx])
  rwa [m]


section Displacement
variable {a b c : Fin 3}

theorem cosetBalance {x y z t : V A} (Q : DirectionQuotient A t)
    (F : V A → Int) (xy : Q.proj x≠Q.proj y) (xz : x≠z)
    (step : ∀ u, Q.proj u=Q.proj x → u≠x → u≠y → u≠z → F u=F (A.add u t)) :
    F (A.add x t)-F x =
      if Q.proj x=Q.proj z then F z-F (A.add z t) else 0 := by
  have same (u) : Q.proj (A.add u t)=Q.proj u :=
    ((Q.same _ _).mpr ⟨_,.generator,rfl⟩).symm
  by_cases e : Q.proj x=Q.proj z
  · have h := flux (A := A) t Q.proj same F (Q.proj x) [x,z] (by simp [xz])
      (by simp [e]) (by
        intro u p miss
        simp at miss
        exact (step u p miss.1 (by grind) miss.2).symm)
    rw [ite_eq_left e]
    simp at h
    omega
  · have h := flux (A := A) t Q.proj same F (Q.proj x) [x] (by simp)
      (by simp) (by
        intro u p miss
        simp at miss
        exact (step u p miss (by grind) (by grind)).symm)
    rw [ite_eq_right e]
    simpa using h

noncomputable def displaced (D : Directions A S) (bc : b≠c) (l h : V A) (i : Nat) :=
  faceAt D bc (if i=0 then l else h)

theorem balance (D : Directions A S) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (out : ¬ CyclicMember A (D.dir b) (D.dir c))
    (crossC : CyclicMember A (D.dir b) (twice A (D.dir c)))
    (Q : DirectionQuotient A (D.dir b)) (o g : V A)
    (ho : ComplementMember A S (D.dir a) o)
    (ok : A.zero≠o ∧ A.zero≠A.add o (D.dir c)) (F : V A → Int)
    (h : ExceptTwo (faceAt D bc o) b (D.dir a) A.zero (D.dir b) g (A.add g (D.dir c)) F) :
    let jump := if Q.proj g=Q.B.zero then F A.zero-F (D.dir b) else F (D.dir b)-F A.zero
    (o=g → F (A.add g (D.dir c))-F g=jump) ∧
    (A.add o (D.dir b)=g → F g-F (A.add g (D.dir c))=jump) := by
  let y := D.dir b
  let z := D.dir c
  let p := A.add o z
  let H := ComplementMember A S (D.dir a)
  have cl := hcl S (D.dir a)
  have hy := horiz D ab.symm
  have hz := horiz D ac.symm
  have hp : H p := cl.plus ho hz
  have po : Q.proj o≠Q.proj p := by
    intro e
    obtain ⟨k,hk,eq⟩ := (Q.same o p).mp e
    have hk' : k = D.dir c := A.add_left_cancel eq
    exact out (hk' ▸ hk)
  have zero : Q.proj o=Q.B.zero ∨ Q.proj p=Q.B.zero := by
    obtain ⟨u,hu,eq | eq⟩ := splitH D ab ac bc crossC (o := A.zero) .zero ho
    · rw [A.zero_add] at eq
      exact .inl ((Q.kernel o).mp (eq ▸ hu))
    · rw [A.zero_add] at eq
      apply Or.inr
      apply (Q.kernel _).mp
      rw [show p=A.add u (twice A (D.dir c)) by unfold p z twice; rw [← eq]; ac_rfl]
      exact .plus hu crossC
  have home {x u} (hx : H x) (e : Q.proj u=Q.proj x) : H u := by
    obtain ⟨v,hv,rfl⟩ := (Q.same x u).mp e.symm
    exact cl.plus hx (incl cl hy hv)
  have off {x u} (ij : b≠c) : ¬ SameUndirEdge x (A.add x y) u (A.add u z) := by
    intro t
    have a₀ : (initial D).edge b x (A.add x y) := .inl rfl
    apply ij
    apply (initial D).unique a₀
    rcases t with ⟨l,r⟩ | ⟨l,r⟩
    · exact .inl ((congrArg (fun v => A.add v z) l).trans r.symm)
    · exact .inr ((congrArg (fun v => A.add v z) r).trans l.symm)
  have step (x) (hx : H x) (n : x≠o) (m : x≠p) (u : x≠A.zero) :
      F x=F (A.add x y) := by
    have f := avoidForward D b u
    rw [A.zero_add] at f
    exact h _ _ hx (original D bc rfl ⟨n,m⟩) f (off bc)
  have left := cosetBalance (z := A.zero) Q F po ok.1.symm
    (fun u e => step u (home ho e))
  have right := cosetBalance (z := A.zero) Q F po.symm ok.2.symm
    (fun u e m n => step u (home hp e) n m)
  rw [Q.zero_eq,A.zero_add] at left right
  have bridge {x} (hx : H x) (hit : x=o ∨ x=A.add o y) (xg : x≠g) :
      F x=F (A.add x z) := by
    apply h x _ hx (moved D bc rfl hit)
    · intro e
      have no := off (x := A.zero) (u := x) bc
      rw [A.zero_add] at no
      exact no (SameUndirEdge.comm e)
    · exact avoidForward D c xg
  have no : A.add o y≠o := fun e => noDouble D b (by
    have t : y=A.zero := A.add_left_cancel (e.trans (A.add_zero _).symm)
    change A.add y y=_
    rw [t,A.zero_add])
  have corner : A.add (A.add o y) z=A.add p y := by unfold p; ac_rfl
  have sign : F (A.add o y)-F o-(F (A.add p y)-F p) =
      if Q.proj o=Q.B.zero then F A.zero-F y else F y-F A.zero := by
    change F (A.add o y)-F o = if Q.proj o=Q.B.zero then F A.zero-F y else 0 at left
    change F (A.add p y)-F p = if Q.proj p=Q.B.zero then F A.zero-F y else 0 at right
    by_cases side : Q.proj o=Q.B.zero
    · have otherSide : Q.proj p≠Q.B.zero := fun h' => po (side.trans h'.symm)
      rw [ite_eq_left side] at left ⊢
      rw [ite_eq_right otherSide] at right
      omega
    · rw [ite_eq_right side] at left ⊢
      rw [ite_eq_left (zero.resolve_left side)] at right
      omega
  constructor
  · intro eq
    subst g
    have r := bridge (cl.plus ho hy) (.inr rfl) no
    rw [corner] at r
    change F p-F o=_
    rw [r] at sign
    exact (by change F p-F o=if Q.proj o=Q.B.zero then F A.zero-F y else F y-F A.zero; omega)
  · intro eq
    subst g
    have r : F o=F p := bridge ho (.inl rfl) no.symm
    have same : Q.proj (A.add o y)=Q.proj o :=
      ((Q.same _ _).mpr ⟨_,.generator,rfl⟩).symm
    change F (A.add o y)-F (A.add (A.add o y) z)=
      if Q.proj (A.add o y)=Q.B.zero then F A.zero-F y else F y-F A.zero
    rw [corner,same]
    omega

theorem offsetRows (D : Directions A S) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (out : ¬ CyclicMember A (D.dir b) (D.dir c))
    (crossC : CyclicMember A (D.dir b) (twice A (D.dir c)))
    {l h g e : V A} (eq : A.add g (D.dir c)=e)
    (hl : ComplementMember A S (D.dir a) l) (hh : ComplementMember A S (D.dir a) h)
    (lo : A.zero≠l ∧ A.zero≠A.add l (D.dir c)) (hi : A.zero≠h ∧ A.zero≠A.add h (D.dir c))
    (side : (A.add l (D.dir b)=g ∧ h=g) ∨ (l=g ∧ A.add h (D.dir b)=g)) :
    Coherent (displaced D bc l h) b (D.dir a) A.zero (D.dir b) g e := by
  subst e
  intro f k hf hk a₀ a₁ g₀ g₁
  let Q := quotient A (D.dir b)
  have bot := balance D ab ac bc out crossC Q l g hl lo f hf
  have top := balance D ab ac bc out crossC Q h g hh hi k hk
  dsimp only at bot top
  rcases side with ⟨u,v⟩ | ⟨u,v⟩
  · have p := bot.2 u
    have q := top.1 v
    by_cases side' : Q.proj g=Q.B.zero
    · rw [ite_eq_left side'] at p q
      omega
    · rw [ite_eq_right side'] at p q
      omega
  · have p := bot.1 u
    have q := top.2 v
    by_cases side' : Q.proj g=Q.B.zero
    · rw [ite_eq_left side'] at p q
      omega
    · rw [ite_eq_right side'] at p q
      omega

end Displacement

section Even
variable {a b c : Fin 3}

theorem evenCase (D : Directions A S) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    {x} (ea : D.dir a=x) (L : LayerChart A S x) (hd : 2≤L.d) (ev : L.d%2=0)
    (idx : (quotient A x).B.order=2)
    (ob : ¬ CyclicMember A x (D.dir b)) (oc : ¬ CyclicMember A x (D.dir c))
    (out : ¬ CyclicMember A (D.dir b) (D.dir c))
    (cy : CyclicMember A (D.dir b) (twice A (D.dir c)))
    (cz : CyclicMember A (D.dir c) (twice A (D.dir b)))
    {r} (P : Period (A := A) (shift L) r) (hr : 9≤r)
    {d} (dl : 2≤d) (du : d+2≤r) (delta : A.add (D.dir c) (multiple A (shift L) d)=D.dir b) :
    HasThreeHamiltonDecomp A S := by
  subst x
  let y := D.dir b
  let z := D.dir c
  let X := multiple A (shift L)
  let v := twice A y
  obtain ⟨j,i,M,pv,py,pgc⟩ := marks P hr dl du v (A.add y z) (fun g => A.add (A.add g y) z)
  let p := X i
  let g := X j
  let w := A.add p z
  let n := A.add p (A.neg z)
  let e := A.add g z
  let l := A.add g (A.neg y)
  let s := A.add g y
  obtain ⟨p0,g0,pg,pd,gd⟩ := marksNe P M (by omega)
  change p≠A.zero at p0
  change g≠A.zero at g0
  change p≠g at pg
  change p≠v at pv
  obtain ⟨hp,kp⟩ := tm (L := L) i
  obtain ⟨hg,kg⟩ := tm (L := L) j
  have cl := hcl S (D.dir a)
  have hy := horiz D ab.symm
  have hz := horiz D ac.symm
  have hl := cl.plus hg (cl.minus hy)
  have he := cl.plus hg hz
  have hw := cl.plus hp hz
  have hn := cl.plus hp (cl.minus hz)
  have hv := cl.plus hy hy
  have kv := doubleIn idx y
  have k₀ : CyclicMember A (D.dir a) A.zero := .zero
  have neg {t} (n : ¬ CyclicMember A (D.dir a) t) : ¬ CyclicMember A (D.dir a) (A.neg t) :=
    fun h => n (by simpa only [A.neg_neg] using CyclicMember.minus h)
  have ow : ¬ CyclicMember A (D.dir a) w := outsideAdd oc kp
  have on' : ¬ CyclicMember A (D.dir a) n := outsideAdd (neg oc) kp
  have oe : ¬ CyclicMember A (D.dir a) e := outsideAdd oc kg
  have ol : ¬ CyclicMember A (D.dir a) l := outsideAdd (neg ob) kg
  have os : ¬ CyclicMember A (D.dir a) s := outsideAdd ob kg
  have wy : w≠y := fun h => pd (A.add_left_cancel ((A.add_comm z p).trans (h.trans delta.symm)))
  have ey : e≠y := fun h => gd (A.add_left_cancel ((A.add_comm z g).trans (h.trans delta.symm)))
  have nz : A.add n z=p := by unfold n; rw [A.add_assoc,A.add_left_neg,A.add_zero]
  have ly : A.add l y=g := by unfold l; rw [A.add_assoc,A.add_left_neg,A.add_zero]
  have ny : n≠y := fun h => py (nz.symm.trans (congrArg (fun x => A.add x z) h))
  have ns : n≠s := fun h => pgc (nz.symm.trans (congrArg (fun x => A.add x z) h))
  have nw : n≠w := fun h => stepLong (A := A) _ (noDouble D c) n
    (by change A.add (A.add n z) z=n; rw [nz]; exact h.symm)
  have we : w≠e := fun h => pg (A.add_right_cancel h)
  have dis : [A.zero,y,v,w,p,n].Nodup := by
    have d₁ : A.zero≠y := different k₀ ob
    have d₂ : A.zero≠v := (noDouble D b).symm
    have d₃ := different k₀ ow
    have d₄ := different k₀ on'
    have d₅ : v≠y := different kv ob
    have d₆ : p≠y := different kp ob
    have d₇ : v≠w := different kv ow
    have d₈ : v≠n := different kv on'
    have d₉ : p≠w := different kp ow
    have d₀ : p≠n := different kp on'
    simp
    grind
  have clear : Clear (A := A) A.zero y w p g e :=
    ⟨different kg oe,g0,different kg ob,different kg ow,pg.symm,
      (different k₀ oe).symm,ey,we.symm,(different kp oe).symm⟩
  have lo : A.zero≠l ∧ A.zero≠A.add l z := by
    refine ⟨different k₀ ol,fun h => ey ?_⟩
    calc
      e = A.add (A.add l y) z := by rw [ly]
      _ = A.add (A.add l z) y := by ac_rfl
      _ = y := by rw [← h,A.zero_add]
  have hi : A.zero≠g ∧ A.zero≠e := ⟨g0.symm,different k₀ oe⟩
  let R := displaced D bc l g
  let J := duo A b c A.zero y v w p n True g e
  have origin (i : Nat) : ComplementMember A S (D.dir a) (if i=0 then l else g) := by
    split
    · exact hl
    · exact hg
  have base (i) : Base (R i) a (D.dir a) := paintBase D ab ac bc _
  have legal : Legal L a R J := by
    apply duoLegal ab.symm ac.symm dis (fun _ => clear) ⟨.zero,hy,hv,hw,hp,hn⟩
    · intro i _
      by_cases z0 : i=0
      · subst i; exact ⟨original D bc (A.zero_add _) lo,fun h => False.elim (Nat.lt_irrefl 0 h)⟩
      rw [show R i=faceAt D bc g by unfold R displaced; rw [ite_eq_right z0]]
      exact ⟨original D bc (A.zero_add _) hi,fun _ =>
        ((faceAt D bc g).regular b).symm (original D bc rfl ⟨(different kg ob).symm,ey.symm⟩)⟩
    · intro i _
      by_cases z0 : i=0
      · subst i
        exact ⟨((faceAt D bc l).regular c).symm (other D bc rfl ⟨different kp ol,by rw [ly]; exact pg⟩),
          fun h => False.elim (Nat.lt_irrefl 0 h)⟩
      rw [show R i=faceAt D bc g by unfold R displaced; rw [ite_eq_right z0]]
      exact ⟨((faceAt D bc g).regular c).symm (other D bc rfl ⟨pg,different kp os⟩),
        fun _ => other D bc nz ⟨(different kg on').symm,ns⟩⟩
    · exact fun _ => ⟨hg,he,moved D bc rfl (.inr ly.symm),moved D bc rfl (.inl rfl)⟩
  have coh : Coherent R b (D.dir a) A.zero y g e :=
    offsetRows D ab ac bc out cy rfl hl hg lo hi (.inl ⟨ly,rfl⟩)
  refine complete L hd base legal ?_ (finishDuo hd base legal ab ac bc
    (fun i _ => painted D ab ac bc (origin i) cy)
    (fun i _ => paintedOther D ab ac bc (origin i) cz) coh)
  intro f T
  apply duoEven hd ev T dis (fun _ => clear) ⟨.zero,hy,hv,hw,hp,hn⟩ (fun _ => ⟨hg,he⟩)
  intro F l₁ l₂ l₃ u₁ u₂ u₃ free
  have h := caps idx oc hz P M (by omega) F
  dsimp only at h
  rw [delta,show A.add (D.dir c) (multiple A (shift L) i)=w from A.add_comm _ _,
    show A.add (D.dir c) (multiple A (shift L) j)=e from A.add_comm _ _] at h
  exact h l₂.symm (l₃ trivial) l₁ u₂.symm (u₃ trivial) u₁
    (fun x hx xp xg x0 xw xe xy => free x hx x0 xy xw xp (fun _ => ⟨xg,xe⟩))

end Even

section Odd
open OddLayer BoundedPlacement
variable {a b c : Fin 3} {r s u P : Nat}

theorem oddIntervals (X Y : Nat → Int) {d k j : Nat}
    (hs : 0<s) (sl : s<d) (dr : d<r) (pp : 0<P) (pr : P<r)
    (kr : k<r) (jr : j<r) (kx : k≠0 ∧ k≠s ∧ k≠d) (jy : j≠0 ∧ j≠P)
    (op : (0<k ∧ k<d ∧ ¬(0<j ∧ j<P)) ∨ (0<j ∧ j<P ∧ ¬(0<k ∧ k<d)))
    (xr : X r=X 0) (yr : Y r=Y 0)
    (lo₁ : X 0=Y 0) (lo₂ : X s=Y P) (hi₁ : X (s+1)=Y 1) (hi₂ : X (d+1)=Y (P+1))
    (through : X d=X 1) (cut : X k=Y j) (cut' : X (k+1)=Y (j+1))
    (freeX : ∀ i, i<r → i≠0 → i≠s → i≠d → i≠k → X i=X (i+1))
    (freeY : ∀ i, i<r → i≠0 → i≠P → i≠j → Y i=Y (i+1)) :
    ∀ i, i<r → X i=X 0 ∧ Y i=X 0 := by
  have fx (l h) (t : 0<l ∧ l≤h ∧ h≤r ∧ (h≤s ∨ s<l) ∧ (h≤d ∨ d<l) ∧ (h≤k ∨ k<l)) :
      X l=X h := interval X t.2.1 (by intro i a b; apply freeX <;> omega)
  have fy (l h) (t : 0<l ∧ l≤h ∧ h≤r ∧ (h≤P ∨ P<l) ∧ (h≤j ∨ j<l)) :
      Y l=Y h := interval Y t.2.1 (by intro i a b; apply freeY <;> omega)
  have restore : X 0=X 1 ∧ X s=X (s+1) ∧ X d=X (d+1) ∧ X k=X (k+1) ∧
      Y 0=Y 1 ∧ Y P=Y (P+1) ∧ Y j=Y (j+1) := by
    rcases op with op | op
    · have y₁ := fy 1 P (by omega)
      have y₂ := fy (P+1) j (by omega)
      have y₃ := fy (j+1) r (by omega)
      have x₁ := fx (d+1) r (by omega)
      by_cases low : k<s
      · have x₂ := fx 1 k (by omega)
        have x₃ := fx (k+1) s (by omega)
        have x₄ := fx (s+1) d (by omega)
        omega
      · have x₂ := fx 1 s (by omega)
        have x₃ := fx (s+1) k (by omega)
        have x₄ := fx (k+1) d (by omega)
        omega
    · have y₁ := fy 1 j (by omega)
      have y₂ := fy (j+1) P (by omega)
      have y₃ := fy (P+1) r (by omega)
      have x₁ := fx 1 s (by omega)
      have x₂ := fx (s+1) d (by omega)
      have x₃ := fx (d+1) k (by omega)
      have x₄ := fx (k+1) r (by omega)
      omega
  obtain ⟨x₀,x₁,x₂,x₃,y₀,y₁,y₂⟩ := restore
  intro i hi
  constructor
  · apply Eq.symm
    apply interval X (Nat.zero_le i)
    intro n _ h
    by_cases a₁ : n=0
    · subst n; exact x₀
    by_cases a₂ : n=s
    · subst n; exact x₁
    by_cases a₃ : n=d
    · subst n; exact x₂
    by_cases a₄ : n=k
    · subst n; exact x₃
    exact freeX n (by omega) a₁ a₂ a₃ a₄
  · refine Eq.symm (lo₁.trans (interval Y (Nat.zero_le i) ?_))
    intro n _ h
    by_cases a₁ : n=0
    · subst n; exact y₀
    by_cases a₂ : n=P
    · subst n; exact y₁
    by_cases a₃ : n=j
    · subst n; exact y₂
    exact freeY n (by omega) a₁ a₂ a₃

def pick (A : FinAbelianGroup) (y t : V A) : Label → V A
  | .x i => multiple A t i
  | .y j => A.add y (multiple A t j)

theorem oddBoundary {x y : V A} {L : LayerChart A S x}
    (idx : (quotient A x).B.order=2) (ob : ¬ CyclicMember A x y)
    (hy : ComplementMember A S x y) (p : Period (A := A) (shift L) r)
    (hs : 0<s) (hu : 0<u) (endL : s+u<r) (pp : 0<P) (pr : P<r)
    {g e : Label} (hg : inRange r g) (he : inRange r e)
    (fg : offPath s u P g) (fe : offPath s u P e)
    (op : (firstComponent s u P g ∧ ¬ firstComponent s u P e) ∨
      (firstComponent s u P e ∧ ¬ firstComponent s u P g))
    (cross : (∃ k j, g=.x k ∧ e=.y j) ∨ (∃ k j, e=.x k ∧ g=.y j))
    (F : V A → Int) :
    let X := multiple A (shift L)
    let Y i := A.add y (X i)
    let val := pick A y (shift L)
    F A.zero=F (Y 0) → F (X s)=F (Y P) →
    F (A.add (X s) (shift L))=F (A.add (Y 0) (shift L)) →
    F (A.add (X (s+u)) (shift L))=F (A.add (Y P) (shift L)) →
    F (X (s+u))=F (A.add A.zero (shift L)) →
    F (val g)=F (val e) → F (A.add (val g) (shift L))=F (A.add (val e) (shift L)) →
    (∀ z, ComplementMember A S x z → z≠A.zero → z≠Y 0 → z≠X s → z≠Y P → z≠X (s+u) →
      z≠val g → z≠val e → F z=F (A.add z (shift L))) →
    ∀ z, ComplementMember A S x z → F z=F A.zero := by
  let X := multiple A (shift L)
  let Y i := A.add y (X i)
  dsimp only
  intro l₁ l₂ h₁ h₂ thru bot top free z hz
  have apart (i j) : X i≠Y j := outsidePlus ob (tm (L := L) i).2 (tm (L := L) j).2
  have ne (i j) (hi : i<r) (hj : j<r) (n : i≠j) : X i≠X j :=
    fun e => n (modIn p hi hj e)
  have next (i) : Y (i+1)=A.add (Y i) (shift L) := (line (A := A) y (shift L) i).symm
  have usePair (k j) (kr : k<r) (jr : j<r) (kx : k≠0 ∧ k≠s ∧ k≠s+u) (jy : j≠0 ∧ j≠P)
      (opp : (0<k ∧ k<s+u ∧ ¬(0<j ∧ j<P)) ∨ (0<j ∧ j<P ∧ ¬(0<k ∧ k<s+u)))
      (lo : F (X k)=F (Y j)) (up : F (A.add (X k) (shift L))=F (A.add (Y j) (shift L)))
      (free' : ∀ z, ComplementMember A S x z → z≠A.zero → z≠Y 0 → z≠X s → z≠Y P →
        z≠X (s+u) → z≠X k → z≠Y j → F z=F (A.add z (shift L))) : F z=F A.zero := by
    have ax (i) (hi : i<r) (nz : i≠0) (ns : i≠s) (nd : i≠s+u) (nk : i≠k) :
        F (X i)=F (X (i+1)) :=
      free' _ (tm (L := L) i).1 (ne i 0 hi p.pos nz) (apart i 0)
        (ne i s hi (by omega) ns) (apart i P) (ne i _ hi endL nd) (ne i k hi kr nk) (apart i j)
    have ay (i) (hi : i<r) (nz : i≠0) (np : i≠P) (nj : i≠j) : F (Y i)=F (Y (i+1)) := by
      rw [next]
      exact free' _ ((hcl S x).plus hy (tm (L := L) i).1) (apart 0 i).symm
        (fun e => ne i 0 hi p.pos nz (A.add_left_cancel e)) (apart s i).symm
        (fun e => ne i P hi pr np (A.add_left_cancel e)) (apart (s+u) i).symm (apart k i).symm
        (fun e => ne i j hi jr nj (A.add_left_cancel e))
    have h := oddIntervals (fun i => F (X i)) (fun i => F (Y i)) hs (by omega) endL pp pr kr jr kx jy opp
      (congrArg F p.close) (congrArg F (closeLine p y)) l₁ l₂
      (h₁.trans (congrArg F (next 0)).symm) (h₂.trans (congrArg F (next P)).symm) thru lo
      (up.trans (congrArg F (next j)).symm) ax ay
    obtain ⟨i,hi,w | w⟩ := twoGrid idx ob hy p hz
    · rw [← w]; exact (h i hi).1
    · rw [← w]; exact (h i hi).2
  rcases cross with ⟨k,j,rfl,rfl⟩ | ⟨k,j,rfl,rfl⟩
  · exact usePair k j hg he fg fe (by simp only [firstComponent] at op; grind) bot top free
  · exact usePair k j he hg fe fg (by simp only [firstComponent] at op; grind)
      bot.symm top.symm (fun z hz a₀ a₁ a₂ a₃ a₄ kx jy => free z hz a₀ a₁ a₂ a₃ a₄ jy kx)


theorem longPath {x i j m n z g e : V A} {L : LayerChart A S x}
    (hd : 2≤L.d) (odd : L.d%2=1)
    (mem : ComplementMember A S x i ∧ ComplementMember A S x j ∧ ComplementMember A S x m ∧
      ComplementMember A S x n ∧ ComplementMember A S x z ∧ ComplementMember A S x g ∧
      ComplementMember A S x e)
    (dis : [i,j,m,n,z,g,e].Nodup)
    {f} (T : VerticalTest L (duo A b c i j m m n z True g e) f)
    (bottom : ∀ F : V A → Int, F i=F j → F m=F n →
      F (A.add m (shift L))=F (A.add j (shift L)) →
      F (A.add z (shift L))=F (A.add n (shift L)) →
      F z=F (A.add i (shift L)) → F g=F e → F (A.add g (shift L))=F (A.add e (shift L)) →
      (∀ v, ComplementMember A S x v → v≠i → v≠j → v≠m → v≠n → v≠z → v≠g → v≠e →
        F v=F (A.add v (shift L))) → ∀ v, ComplementMember A S x v → F v=F A.zero) :
    Uniform L f := by
  let J := duo A b c i j m m n z True g e
  obtain ⟨hi,hj,hm,hn,hz,hg,he⟩ := mem
  simp at dis
  have first (l) : J l b (endpoint i m l) j := .inl ⟨rfl,rfl,rfl⟩
  have second (l) : J l c (endpoint m z l) n := .inr (.inl ⟨rfl,rfl,rfl⟩)
  let path v := v=i ∨ v=j ∨ v=m ∨ v=n ∨ v=z
  have strand : Strand L J f i z path := by
    refine ⟨hi,hz,.inl rfl,.inr (.inr (.inr (.inr rfl))),?_,?_⟩
    · intro l lo up v hv
      have u₁ := (T.cap up (first l)).1
      have u₂ := (T.cap up (second l)).1
      have v₁ := (T.cap (by omega) (first (l-1))).2
      have v₂ := (T.cap (by omega) (second (l-1))).2
      rw [show l-1+1=l by omega] at v₁ v₂
      unfold path at hv
      unfold endpoint at u₁ u₂ v₁ v₂
      have parity : (l%2=0 ↔ (l-1)%2≠0) := by omega
      grind
    · rintro l lo _ ⟨k,p,q,h,r'⟩
      unfold J duo lane endpoint at h
      unfold endpoint at r'
      grind
  have off (v) (p : ¬ path v) (l) (h : 0<l ∨ (v≠g ∧ v≠e)) : ¬ touches J l v := by
    rintro ⟨k,u₁,u₂,a₁,a₂⟩
    unfold J duo lane endpoint at a₁
    unfold path at p
    grind
  apply ends hd T
  · intro v
    by_cases hv : path v
    · exact .inl ⟨_,_,_,strand,hv⟩
    · exact .inr (fun l lo _ => off v hv l (.inl lo))
  have zf : ¬ touches J 0 z := by
    rintro ⟨k,p,q,h,r'⟩
    simp [J,duo,lane,endpoint] at h
    grind
  have thru := along hd T strand zf
  rw [endpoint,ite_eq_right (by omega : ¬ L.d%2=0)] at thru
  have top {v} (hv : ComplementMember A S x v) (p : ¬ path v) :
      f 1 v=f 0 (A.add v (shift L)) :=
    (interval (fun l => f l v) (show 1≤L.d-1 by omega)
      (fun l ll lu => T.free (by omega) hv (off v p l (.inl ll)))).trans (T.wrap _ hv)
  have cut := T.cap (i := 0) (m := b) (x := g) (y := e) (by omega) (.inr (.inr ⟨trivial,rfl,rfl,rfl,rfl⟩))
  have last : (L.d-2)%2≠0 := by omega
  apply bottom (f 0) (T.cap (by omega) (first 0)).1 (T.cap (by omega) (second 0)).1
    (lastCap hd T (m := b) hm hj (.inl ⟨rfl,by rw [endpoint,ite_eq_right last],rfl⟩))
    (lastCap hd T (m := c) hz hn (.inr (.inl ⟨rfl,by rw [endpoint,ite_eq_right last],rfl⟩)))
    thru cut.1 ((top hg (by unfold path; grind)).symm.trans (cut.2.trans
      (top he (by unfold path; grind))))
  intro v hv vi vj vm vn vz vg ve
  exact straight hd T hv (fun l _ => off v (by unfold path; grind) l (.inr ⟨vg,ve⟩))

theorem pathLegal {x j m n z g e : V A} {L : LayerChart A S x} {R : Nat → Fact A S}
    (ab : a≠b) (ac : a≠c)
    (mem : ComplementMember A S x A.zero ∧ ComplementMember A S x j ∧ ComplementMember A S x m ∧
      ComplementMember A S x n ∧ ComplementMember A S x z ∧ ComplementMember A S x g ∧
      ComplementMember A S x e)
    (dis : [A.zero,j,m,n,z,g,e].Nodup)
    (lo : (R 0).edge b A.zero j ∧ (R 0).edge c m n ∧ (R 0).edge b g e)
    (high : ∀ i, 0<i → (R i).edge b A.zero j ∧ (R i).edge c m n ∧
      (R i).edge b j m ∧ (R i).edge c n z ∧ (R i).edge b g e) :
    Legal L a R (duo A b c A.zero j m m n z True g e) := by
  simp at dis
  obtain ⟨h₀,hj,hm,hn,hz,hg,he⟩ := mem
  have good (i l) (il : l=i ∨ l=i+1) :
      (R l).edge b (endpoint A.zero m i) j ∧ (R l).edge c (endpoint m z i) n := by
    by_cases zero : l=0
    · have eq : i=0 := by omega
      rw [zero,eq]; exact ⟨lo.1,lo.2.1⟩
    obtain ⟨a₁,a₂,a₃,a₄,_⟩ := high l (by omega)
    unfold endpoint
    split
    · exact ⟨a₁,a₂⟩
    · exact ⟨((R l).regular _).symm a₃,((R l).regular _).symm a₄⟩
  constructor
  · intro i k p q _ h
    have s₁ := good i i (.inl rfl)
    have s₂ := good i (i+1) (.inr rfl)
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨_,rfl,rfl,rfl,rfl⟩
    · exact ⟨ab.symm,by unfold endpoint; split <;> assumption,hj,s₁.1,s₂.1⟩
    · exact ⟨ac.symm,by unfold endpoint; split <;> assumption,hn,s₁.2,s₂.2⟩
    · exact ⟨ab.symm,hg,he,lo.2.2,(high 1 (by decide)).2.2.2.2⟩
  · intro i k p q l v w _ h t r'
    unfold duo lane endpoint at h t
    grind
  · intro i k p q l v w _ h t r'
    unfold duo lane endpoint at h t
    unfold SameUndirEdge at r'
    have parity : (i%2=0 ↔ (i+1)%2≠0) := by omega
    grind


theorem placedOdd (D : Directions A S) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    {x} (ea : D.dir a=x) (L : LayerChart A S x) (hd : 2≤L.d) (odd : L.d%2=1)
    (idx : (quotient A x).B.order=2)
    (ob : ¬ CyclicMember A x (D.dir b))
    (out : ¬ CyclicMember A (D.dir b) (D.dir c))
    (cy : CyclicMember A (D.dir b) (twice A (D.dir c)))
    (cz : CyclicMember A (D.dir c) (twice A (D.dir b)))
    (p : Period (A := A) (shift L) r)
    (hs : 2≤s) (hu : 2≤u) (endL : s+u<r) (pp : 0<P) (pr : P<r)
    (es : multiple A (shift L) s=twice A (D.dir b))
    (eu : multiple A (shift L) u=twice A (D.dir c))
    (ep : multiple A (shift L) P=A.add (D.dir b) (D.dir c))
    {g e l h : Label} (pl : Placement r s u P g e l h)
    (rg : inRange r g) (re : inRange r e) (rl : inRange r l) (rh : inRange r h) :
    HasThreeHamiltonDecomp A S := by
  classical
  subst x
  let y := D.dir b
  let z := D.dir c
  let X := multiple A (shift L)
  let Y i := A.add y (X i)
  let V₀ := pick A y (shift L)
  let H := ComplementMember A S (D.dir a)
  let cl := hcl S (D.dir a)
  have hy := horiz D ab.symm
  have home (i) : H (V₀ i) := by
    cases i with
    | x i => exact (tm (L := L) i).1
    | y j => exact cl.plus hy (tm (L := L) j).1
  have apart (i j) : X i≠Y j := outsidePlus ob (tm (L := L) i).2 (tm (L := L) j).2
  have inj {i j} (hi : inRange r i) (hj : inRange r j) (eq : V₀ i=V₀ j) : i=j := by
    cases i with
    | x i =>
      cases j with
      | x j => exact congrArg Label.x (modIn p hi hj eq)
      | y j => exact False.elim (apart i j eq)
    | y i =>
      cases j with
      | x j => exact False.elim (apart j i eq.symm)
      | y j => exact congrArg Label.y (modIn p hi hj (A.add_left_cancel eq))
  have bx (i) : V₀ (addB r s i)=A.add (V₀ i) y := by
    cases i with
    | x i => exact A.add_comm _ _
    | y j =>
      change multiple A (shift L) ((j+s)%r)=A.add (A.add y (X j)) y
      rw [p.reduce,multAdd,es]
      change A.add (X j) (A.add y y)=_
      ac_rfl
  have cx (i) : V₀ (addC r s P i)=A.add (V₀ i) z := by
    cases i with
    | y j =>
      change multiple A (shift L) ((j+P)%r)=A.add (A.add y (X j)) z
      rw [p.reduce,multAdd,ep]
      change A.add (X j) (A.add y z)=_
      ac_rfl
    | x i =>
      let t := r+i+P-s
      change A.add y (multiple A (shift L) (t%r))=A.add (X i) z
      rw [p.reduce]
      apply A.add_right_cancel (x := multiple A (shift L) s)
      rw [A.add_assoc y,← multAdd,show t+s=r+i+P by unfold t; omega,
        multAdd,multAdd,p.close,A.zero_add,ep,es]
      change A.add y (A.add (X i) (A.add y z))=A.add (A.add (X i) z) (A.add y y)
      ac_rfl
  have br {i} (hi : inRange r i) : inRange r (addB r s i) := by
    cases i with
    | x _ => exact hi
    | y _ => exact Nat.mod_lt _ p.pos
  have cr (i) : inRange r (addC r s P i) := by
    cases i <;> exact Nat.mod_lt _ p.pos
  have keepsB {i j} (hi : inRange r i) (hj : inRange r j) (ok : keeps (addC r s P) i j) :
      V₀ j≠V₀ i ∧ V₀ j≠A.add (V₀ i) z :=
    ⟨fun w => ok.1 (inj hj hi w),fun w => ok.2 (inj hj (cr i) (w.trans (cx i).symm))⟩
  have keepsC {i j} (hi : inRange r i) (hj : inRange r j) (ok : keeps (addB r s) i j) :
      V₀ j≠V₀ i ∧ V₀ j≠A.add (V₀ i) y :=
    ⟨fun w => ok.1 (inj hj hi w),fun w => ok.2 (inj hj (br hi) (w.trans (bx i).symm))⟩
  have x₀ : inRange r (.x 0) := p.pos
  have x₁ : inRange r (.x s) := show s<r by omega
  have y₀ : inRange r (.y 0) := p.pos
  have y₁ : inRange r (.y P) := pr
  have bot := keepsB rl x₀ pl.bottom_b
  have top := keepsB rh x₀ pl.upper_bx
  have ge : A.add (V₀ g) z=V₀ e := (cx g).symm.trans (congrArg V₀ pl.finish_eq)
  have side : (A.add (V₀ l) y=V₀ g ∧ V₀ h=V₀ g) ∨ (V₀ l=V₀ g ∧ A.add (V₀ h) y=V₀ g) := by
    rcases pl.origins with ⟨p₁,p₂⟩ | ⟨p₁,p₂⟩
    · exact .inl ⟨(bx l).symm.trans (congrArg V₀ p₁),congrArg V₀ p₂⟩
    · exact .inr ⟨congrArg V₀ p₁,(bx h).symm.trans (congrArg V₀ p₂)⟩
  have cross' : (∃ k j, g=.x k ∧ e=.y j) ∨ (∃ k j, e=.x k ∧ g=.y j) := by
    rw [← pl.finish_eq]
    cases g with
    | x k => exact .inl ⟨k,_,rfl,rfl⟩
    | y j => exact .inr ⟨_,j,rfl,rfl⟩
  have free {v} (rv : inRange r v) (off : offPath s u P v) :
      V₀ v≠A.zero ∧ V₀ v≠Y 0 ∧ V₀ v≠X s ∧ V₀ v≠Y P ∧ V₀ v≠X (s+u) := by
    have no {i} (hi : inRange r i) (ne : v≠i) : V₀ v≠V₀ i := fun e => ne (inj rv hi e)
    exact ⟨no x₀ (by cases v <;> simp [offPath] at off ⊢ <;> grind),
      no y₀ (by cases v <;> simp [offPath] at off ⊢ <;> grind),
      no x₁ (by cases v <;> simp [offPath] at off ⊢ <;> grind),
      no y₁ (by cases v <;> simp [offPath] at off ⊢ <;> grind),
      no (i := .x (s+u)) endL (by cases v <;> simp [offPath] at off ⊢ <;> grind)⟩
  have dis : [A.zero,Y 0,X s,Y P,X (s+u),V₀ g,V₀ e].Nodup := by
    have fg := free rg pl.free_start
    have fe := free re pl.free_finish
    have gg : V₀ g≠V₀ e := fun h' => noDouble D c (by
      have q : z=A.zero := A.add_left_cancel (ge.trans (h'.symm.trans (A.add_zero _).symm))
      change A.add z z=_; rw [q,A.zero_add])
    have a₁ : A.zero≠Y 0 := apart 0 0
    have a₂ : A.zero≠Y P := apart 0 P
    have a₃ : A.zero≠X s := fun e => (show 0≠s by omega) (modIn p p.pos (by omega) e)
    have a₄ : A.zero≠X (s+u) := fun e => (show 0≠s+u by omega) (modIn p p.pos endL e)
    have a₅ : Y 0≠Y P := fun e => (Nat.ne_of_lt pp) (modIn p p.pos pr (A.add_left_cancel e))
    have a₆ : X s≠X (s+u) := fun e => (show s≠s+u by omega) (modIn p (i := s) (by omega) endL e)
    have a₇ := apart s 0
    have a₈ := apart s P
    have a₉ := apart (s+u) 0
    have a₀ := apart (s+u) P
    simp
    grind
  have mem : H A.zero ∧ H (Y 0) ∧ H (X s) ∧ H (Y P) ∧ H (X (s+u)) ∧ H (V₀ g) ∧ H (V₀ e) :=
    ⟨.zero,home (.y 0),home (.x s),home (.y P),home (.x (s+u)),home g,home e⟩
  let R := displaced D bc (V₀ l) (V₀ h)
  let J := duo A b c A.zero (Y 0) (X s) (X s) (Y P) (X (s+u)) True (V₀ g) (V₀ e)
  have b₀ : A.add A.zero y=Y 0 := (A.zero_add _).trans (A.add_zero _).symm
  have b₁ : A.add (Y 0) y=X s := by
    change A.add (A.add (D.dir b) A.zero) (D.dir b)=multiple A (shift L) s
    rw [A.add_zero,es] <;> rfl
  have c₀ : A.add (X s) z=Y P := by
    unfold Y X y z; rw [es,ep,twice,A.add_assoc]
  have c₁ : A.add (Y P) z=X (s+u) := by
    unfold Y X y z
    rw [multAdd,es,eu,ep]
    unfold twice; ac_rfl
  have left := moved D bc ge (o := V₀ l) (by grind)
  have right := moved D bc ge (o := V₀ h) (by grind)
  have legal : Legal L a R J := by
    apply pathLegal ab ac mem dis
    · exact ⟨original D bc b₀ bot,other D bc c₀ (keepsC rl x₁ pl.bottom_c),left⟩
    · intro i hi
      rw [show R i=faceAt D bc (V₀ h) by unfold R displaced; rw [ite_eq_right (by omega : i≠0)]]
      exact ⟨original D bc b₀ top,other D bc c₀ (keepsC rh x₁ pl.upper_cx),
        original D bc b₁ (keepsB rh y₀ pl.upper_by),other D bc c₁ (keepsC rh y₁ pl.upper_cy),right⟩
  have coh := offsetRows D ab ac bc out cy ge (home l) (home h) bot top side
  have base (i) : Base (R i) a (D.dir a) := paintBase D ab ac bc _
  have oh (i : Nat) : H (if i=0 then V₀ l else V₀ h) := by split <;> exact home _
  refine complete L hd base legal ?_ (finishDuo hd base legal ab ac bc
    (fun i _ => painted D ab ac bc (oh i) cy)
    (fun i _ => paintedOther D ab ac bc (oh i) cz) ?_)
  · exact fun _ T => longPath hd odd mem dis T
      (oddBoundary idx ob hy p (by omega) (by omega) endL pp pr rg re
        pl.free_start pl.free_finish pl.opposite cross')
  · have eq : Y 0=y := A.add_zero _
    rw [eq]
    exact coh
end Odd

section Choice
variable {a b c : Fin 3} {r : Nat}

theorem insideDouble (D : Directions A S) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (L : LayerChart A S (D.dir a))
    (idx : (quotient A (D.dir a)).B.order=2)
    (ob : ¬ CyclicMember A (D.dir a) (D.dir b)) (oc : ¬ CyclicMember A (D.dir a) (D.dir c))
    (out : ¬ CyclicMember A (D.dir b) (D.dir c))
    (cy : CyclicMember A (D.dir b) (twice A (D.dir c))) :
    ¬ CyclicMember A (D.dir b) (shift L) ∧
      CyclicMember A (twice A (D.dir b)) (twice A (shift L)) := by
  let t := shift L
  let cl := hcl S (D.dir a)
  have db := doubleIn idx (D.dir b)
  have both := (L.intersection _).mpr (CyclicMember.generator (A := A) (s := t))
  constructor
  · intro h
    rcases twoSheet idx ob (D.dir c) with h' | ⟨u,hu,e⟩
    · exact oc h'
    · have m := (L.intersection u).mp ⟨diff cl (horiz D ab.symm) (horiz D ac.symm) e,hu⟩
      exact out (e ▸ CyclicMember.plus .generator (sub h m))
  · apply evenInside (cycCl (A := A) _) ob db (.plus both.2 both.2)
    obtain ⟨u,v,hu,hv,eq⟩ := spanTwo D ab ac bc both.1
    have h : t=A.add u v := eq.symm
    change CyclicMember A _ (twice A t)
    rw [h,show twice A (A.add u v)=A.add (twice A u) (twice A v) by unfold twice; ac_rfl]
    exact .plus (.plus hu hu) (sub cy (sub2 hv))

theorem longSign {x t : V A} (p : Period (A := A) t r) (hr : 9≤r)
    (n : ¬ CyclicMember A x t)
    (h : CyclicMember A t (twice A x))
    (k : CyclicMember A (twice A x) (twice A t)) :
    ∃ e s, 2≤s ∧ 2*s<r ∧ multiple A t s=twice A (sign A e x) := by
  have long : twice A (twice A x)≠A.zero := by
    intro short
    have z : twice A (twice A t)=A.zero := by
      rcases twoValues short k with m | m
      · rw [m]; exact A.zero_add _
      · rw [m]; exact short
    have four : multiple A t 4=A.zero := by
      simpa only [multiple,A.zero_add,twice,A.add_assoc] using z
    have bad := modIn p (i := 4) (j := 0) (by omega) p.pos four
    omega
  obtain ⟨e,s,lo,hi,eq⟩ := shortSign p h long
  have w : multiple A t s=twice A (sign A e x) := by
    rw [eq]; cases e
    · rfl
    · exact A.neg_add _ _
  have one : s≠1 := by
    intro z
    rw [z] at w
    have eq' : t=twice A (sign A e x) := (A.zero_add _).symm.trans w
    exact n (eq'.symm ▸ CyclicMember.plus (signIn A e x).1 (signIn A e x).1)
  exact ⟨e, s, by omega, by omega, w⟩

theorem oddCase (D : Directions A S) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    {x} (ea : D.dir a=x) (L : LayerChart A S x) (hd : 2≤L.d) (odd : L.d%2=1)
    (idx : (quotient A x).B.order=2)
    (ob : ¬ CyclicMember A x (D.dir b)) (oc : ¬ CyclicMember A x (D.dir c))
    (out : ¬ CyclicMember A (D.dir b) (D.dir c))
    (cy : CyclicMember A (D.dir b) (twice A (D.dir c)))
    (cz : CyclicMember A (D.dir c) (twice A (D.dir b)))
    (p : Period (A := A) (shift L) r) (hr : 10≤r)
    {s u} (hs : 2≤s) (hu : 2≤u) (sb : 2*s<r) (ub : 2*u<r)
    (es : multiple A (shift L) s=twice A (D.dir b))
    (eu : multiple A (shift L) u=twice A (D.dir c)) : HasThreeHamiltonDecomp A S := by
  subst x
  let y := D.dir b
  let z := D.dir c
  have rel : CyclicMember A (D.dir a) (A.add y z) := by
    rcases twoSheet idx ob z with h | ⟨w,hw,e⟩
    · exact False.elim (oc h)
    rw [← e,← A.add_assoc]
    exact .plus (doubleIn idx _) hw
  obtain ⟨P,pr,ep⟩ := repIn p ((L.intersection _).mp
    ⟨(hcl S _).plus (horiz D ab.symm) (horiz D ac.symm),rel⟩)
  have pp : 0<P := by
    by_cases eq : P=0
    · rw [eq] at ep
      exact False.elim ((D.distinct b c bc).2
        (A.add_right_cancel (ep.symm.trans (A.add_left_neg _).symm)))
    · omega
  have relation : (2*P)%r=s+u := by
    refine modIn p (Nat.mod_lt _ p.pos) (by omega) ?_
    rw [p.reduce,show 2*P=P+P by omega,multAdd,multAdd,ep,es,eu]
    change A.add (A.add y z) (A.add y z) = A.add (A.add y y) (A.add z z)
    ac_rfl
  have bounded : ∃ g e l h, OddLayer.Placement r s u P g e l h ∧
      BoundedPlacement.inRange r g ∧ BoundedPlacement.inRange r e ∧
      BoundedPlacement.inRange r l ∧ BoundedPlacement.inRange r h := by
    obtain ⟨g,e,l,h,pl⟩ := OddLayer.placements_exhaustive hr hs hu sb ub pr relation
    by_cases ok : BoundedPlacement.inRange r g ∧ BoundedPlacement.inRange r e ∧
        BoundedPlacement.inRange r l ∧ BoundedPlacement.inRange r h
    · exact ⟨g,e,l,h,pl,ok⟩
    · exact BoundedPlacement.placements hr hs hu sb ub pr relation
  obtain ⟨g,e,l,h,pl,rg,re,rl,rh⟩ := bounded
  exact placedOdd D ab ac bc rfl L hd odd idx ob out cy cz p hs hu (by omega) pp pr
    es eu ep pl rg re rl rh
end Choice

theorem resolve_subcase_1b (B : ZeroInvBaselines)
    (A : FinAbelianGroup) (S : SixRegCayley A) (D : Directions A S) (a b c : Fin 3)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (idx : (quotient A (D.dir a)).B.order=2)
    (ob : ¬ CyclicMember A (D.dir a) (D.dir b))
    (oc : ¬ CyclicMember A (D.dir a) (D.dir c))
    (cont : ∀ i, ∃ j, j≠i ∧ CyclicMember A (D.dir i) (A.add (D.dir j) (D.dir j)))
    (out : ¬ CyclicMember A (D.dir b) (D.dir c))
    (out' : ¬ CyclicMember A (D.dir c) (D.dir b)) : HasThreeHamiltonDecomp A S := by
  classical
  apply Classical.byContradiction
  intro fail
  obtain ⟨cy,no⟩ := cross B D ab ac bc idx ob oc cont fail
  have cz := (cross B D ac ab bc.symm idx oc ob cont fail).1
  obtain ⟨L⟩ := layersExist A S (D.dir a)
  have hd := proper D ab ac bc cy no L
  obtain ⟨r,p⟩ := periodExists (A := A) (shift L)
  have hr := wideTwo B D ab idx ob p fail
  have signCase (e f : Bool) :
      ∃ E : Directions A S, E.dir a=D.dir a ∧ E.dir b=sign A e (D.dir b) ∧
        E.dir c=sign A f (D.dir c) ∧
        ¬ CyclicMember A (D.dir a) (E.dir b) ∧ ¬ CyclicMember A (D.dir a) (E.dir c) ∧
        ¬ CyclicMember A (E.dir b) (E.dir c) ∧
        CyclicMember A (E.dir b) (twice A (E.dir c)) ∧ CyclicMember A (E.dir c) (twice A (E.dir b)) := by
    obtain ⟨E,ea,eb,ec⟩ := chooseSigns D ab ac bc e f
    have sb := signIn A e (D.dir b)
    have sc := signIn A f (D.dir c)
    refine ⟨E,ea,eb,ec,?_⟩
    rw [eb,ec]
    exact ⟨fun h => ob (sub h sb.2),fun h => oc (sub h sc.2),
      fun h => out (sub sb.1 (sub h sc.2)),
      sub sb.2 (sub cy (sub2 sc.1)),sub sc.2 (sub cz (sub2 sb.1))⟩
  apply fail
  by_cases ev : L.d%2=0
  · obtain ⟨e,sep⟩ := deltaChoice D bc (shift L)
    obtain ⟨E,ea,eb,ec,b',c',outE,cyE,czE⟩ := signCase false e
    change E.dir b=D.dir b at eb
    have reverse : A.add (E.dir b) (A.neg (E.dir c)) =
        A.neg (A.add (sign A e (D.dir c)) (A.neg (D.dir b))) := by
      rw [eb,ec,A.neg_add,A.neg_neg,A.add_comm]
    have sep' : let v := A.add (E.dir b) (A.neg (E.dir c))
                v≠A.zero ∧ v≠shift L ∧ v≠A.neg (shift L) := by
      dsimp only
      rw [reverse]
      obtain ⟨a₀,a₁,a₂⟩ := sep
      refine ⟨fun h => a₀ ?_,fun h => a₂ ?_,fun h => a₁ ?_⟩
      · simpa only [A.neg_neg,A.neg_zero] using congrArg A.neg h
      · simpa only [A.neg_neg] using congrArg A.neg h
      · simpa only [A.neg_neg] using congrArg A.neg h
    obtain ⟨d,dl,du,de⟩ := offset idx c' b' (by rw [← ea]; exact horiz E ac.symm)
      (by rw [← ea]; exact horiz E ab.symm) p sep'
    exact evenCase E ab ac bc ea L hd ev idx b' c' outE cyE czE p hr dl du de
  obtain ⟨nb,kb⟩ := insideDouble D ab ac bc L idx ob oc out cy
  obtain ⟨nc,kc⟩ := insideDouble D ac ab bc.symm L idx oc ob out' cz
  have evenR := evenOf (x := shift L) (k := r)
    (fun h => nb (sub (sub (dbl (A := A) _) kb) h)) (by rw [p.close]; exact .zero)
  have db := (L.intersection _).mp ⟨(hcl S _).plus (horiz D ab.symm) (horiz D ab.symm),
    doubleIn idx (D.dir b)⟩
  have dc := (L.intersection _).mp ⟨(hcl S _).plus (horiz D ac.symm) (horiz D ac.symm),
    doubleIn idx (D.dir c)⟩
  obtain ⟨e,s,hs,sb,es⟩ := longSign p hr nb db kb
  obtain ⟨f,u,hu,ub,eu⟩ := longSign p hr nc dc kc
  obtain ⟨E,ea,eb,ec,b',c',outE,cyE,czE⟩ := signCase e f
  exact oddCase E ab ac bc ea L hd (by omega) idx b' c' outE cyE czE p
    (by omega) hs hu sb ub (by rw [eb]; exact es) (by rw [ec]; exact eu)

end AlspachSixReg.ZeroInvSubcase1b
