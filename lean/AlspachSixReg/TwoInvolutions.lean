import AlspachSixReg.SpecGate
import AlspachSixReg.Reflection
import AlspachSixReg.BundleSeeds
import AlspachSixReg.TwistedBundle
import AlspachSixReg.TwistedBundleInsert

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace AlspachSixReg

def FGraphAllProp : Prop :=
  ∀ (k l p q : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : 5 ≤ k + l)
    (hp : p < 4) (hq : q < 4),
    HasEdgeIdTwoDecomp (FGraphAlg k l p q hk hl hkl hp hq)

namespace TwoInv

noncomputable section

abbrev X := tbXor

theorem two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
theorem three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
theorem four : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

theorem xzero : ∀ x : Fin 4, X x 0 = x := by decide
theorem zerox : ∀ x : Fin 4, X 0 x = x := by decide
theorem xself : ∀ x : Fin 4, X x x = 0 := by decide
theorem xcomm : ∀ x y : Fin 4, X x y = X y x := by decide
theorem xassoc : ∀ x y z : Fin 4, X (X x y) z = X x (X y z) := by decide
theorem xundo : ∀ x y : Fin 4, X (X x y) y = x := by decide
theorem xback : ∀ x a b : Fin 4, X (X x (X a b)) b = X x a := by decide
theorem xinj : ∀ x y a : Fin 4, X x a = X y a → x = y := by decide
theorem xtip : ∀ x a d : Fin 4, X (X x (X a d)) d = X x a := by decide

def U {α : Type} (p q : α × α) : Prop := p = q ∨ p = q.swap

def mpair {α β : Type} (f : α → β) (p : α × α) : β × β := (f p.1, f p.2)

theorem usame {n : Nat} {p q : Fin n × Fin n} :
    U p q ↔ SameUndirEdge p.1 p.2 q.1 q.2 := by
  cases p
  cases q
  simp [U, SameUndirEdge, Prod.swap]

theorem urev {α : Type} {p q : α × α} (h : U p q) : U p.swap q := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem usym {α : Type} {p q : α × α} (h : U p q) : U q p := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem utrans {α : Type} {p q r : α × α} (h : U p q) (g : U q r) : U p r := by
  rcases h with rfl | rfl
  · exact g
  · exact urev g

theorem umap {α β : Type} (f : α → β) {p q : α × α} (h : U p q) :
    U (mpair f p) (mpair f q) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

def inv {α β : Type} (f : α → β) (hf : IsBijective f) (y : β) : α :=
  Classical.choose (hf.2 y)

theorem invR {α β : Type} (f : α → β) (hf : IsBijective f) (y : β) :
    f (inv f hf y) = y := Classical.choose_spec (hf.2 y)

theorem invL {α β : Type} (f : α → β) (hf : IsBijective f) (x : α) :
    inv f hf (f x) = x := hf.1 _ _ (invR f hf _)

theorem bound {a b : Nat} (f : Fin a → Fin b) (hf : Function.Injective f) : a ≤ b := by
  have nd : ((List.finRange a).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange a).imp (fun hn he => hn (hf he)))
  have h := nd.length_le_of_subset (l₂ := List.finRange b) (fun _ _ => List.mem_finRange _)
  simpa using h

theorem full {a b : Nat} (hab : a = b) (f : Fin a → Fin b) (hf : Function.Injective f) :
    IsBijective f := by
  subst b
  refine ⟨fun _ _ h => hf h, ?_⟩
  intro y
  classical
  by_cases h : ∃ x, f x = y
  · exact h
  · let g (t : Fin (a + 1)) : Fin a :=
      if ht : t.val < a then f ⟨t.val, ht⟩ else y
    have hg : Function.Injective g := by
      intro i j hij
      by_cases hi : i.val < a <;> by_cases hj : j.val < a
      · simp only [g, dite_eq_left hi, dite_eq_left hj] at hij
        have hv : (⟨i.val, hi⟩ : Fin a).val = (⟨j.val, hj⟩ : Fin a).val := congrArg Fin.val (hf hij)
        exact Fin.ext hv
      · simp only [g, dite_eq_left hi, dite_eq_right hj] at hij
        exact False.elim (h ⟨_, hij⟩)
      · simp only [g, dite_eq_right hi, dite_eq_left hj] at hij
        exact False.elim (h ⟨_, hij.symm⟩)
      · apply Fin.ext
        omega
    have bad := bound g hg
    omega

def block {a b : Nat} (z : Fin a × Fin b) : Fin (a * b) :=
  ⟨z.2.val + b * z.1.val, by
    have h := Nat.mul_le_mul_left b z.1.isLt
    rw [Nat.mul_succ, Nat.mul_comm b a] at h
    have ht := z.2.isLt
    omega⟩

theorem blockBij {a b : Nat} : IsBijective (@block a b) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have e : x.val + b * i.val = y.val + b * j.val := congrArg Fin.val h
    have hb : 0 < b := Nat.zero_lt_of_lt x.isLt
    have p := congrArg (fun n => n / b) e
    have q := congrArg (fun n => n % b) e
    simp only [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt x.isLt,
      Nat.div_eq_of_lt y.isLt, Nat.zero_add] at p
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt,
      Nat.mod_eq_of_lt y.isLt] at q
    exact Prod.ext (Fin.ext p) (Fin.ext q)
  · intro t
    have hb : 0 < b := by
      cases b with
      | zero => exact Fin.elim0 (Fin.cast (Nat.mul_zero a) t)
      | succ b => exact Nat.zero_lt_succ b
    refine ⟨(⟨t.val / b, (Nat.div_lt_iff_lt_mul hb).2 t.isLt⟩,
      ⟨t.val % b, Nat.mod_lt _ hb⟩), Fin.ext (Nat.mod_add_div _ _)⟩

def unb {a b : Nat} := inv (@block a b) blockBij

@[simp] theorem unb_block {a b : Nat} (z : Fin a × Fin b) : unb (block z) = z :=
  invL _ _ _

@[simp] theorem block_unb {a b : Nat} (t : Fin (a * b)) : block (unb t) = t :=
  invR _ _ _

theorem gridOnto {a b c d : Nat} (h : a * b = c * d)
    (f : Fin a × Fin b → Fin c × Fin d) (hf : Function.Injective f) :
    Function.Surjective f := by
  let g (t : Fin (a*b)) := block (f (unb t))
  have hg : Function.Injective g := by
    intro u v e
    have he := hf (blockBij.1 _ _ e)
    simpa using congrArg (@block a b) he
  intro z
  obtain ⟨t,ht⟩ := (full h g hg).2 (block z)
  exact ⟨unb t, blockBij.1 _ _ ht⟩

theorem packBij {n : Nat} :
    IsBijective (fun p : Fin n × Fin 4 => tbPack p.1 p.2) := by
  constructor
  · rintro ⟨f,x⟩ ⟨g,y⟩ h
    obtain rfl := tbPackBase h
    exact Prod.ext rfl (tbPackLabel f h)
  · intro v
    refine ⟨(⟨v.val / 4, by have h := v.isLt; omega⟩, tbLow v.val), ?_⟩
    apply Fin.ext
    change 4 * (v.val / 4) + v.val % 4 = v.val
    omega

def rect {n : Nat} {α : Type} (f : Fin n → Fin 4 → α) (v : Fin (4*n)) : α :=
  let z := inv (fun p : Fin n × Fin 4 => tbPack p.1 p.2) packBij v
  f z.1 z.2

@[simp] theorem rectPack {n : Nat} {α : Type} (f : Fin n → Fin 4 → α)
    (i : Fin n) (x : Fin 4) : rect f (tbPack i x) = f i x := by
  exact congrArg (fun p : Fin n × Fin 4 => f p.1 p.2)
    (invL (fun p : Fin n × Fin 4 => tbPack p.1 p.2) packBij (i,x))

def firstV {n : Nat} (h : 0 < n) : Fin n := ⟨0,h⟩
def lastV {n : Nat} (h : 0 < n) : Fin n := ⟨n-1,by omega⟩
def ix {n : Nat} (h : 0 < n) (t : Nat) : Fin n := ⟨t % n, Nat.mod_lt _ h⟩
def rot {n : Nat} (j : Fin n) (t : Nat) : Fin n := ix j.pos (j.val+t)

theorem ix_lt {n t : Nat} (h : t < n) :
    ix (Nat.zero_lt_of_lt h) t = (⟨t,h⟩ : Fin n) := Fin.ext (Nat.mod_eq_of_lt h)

theorem rot0 {n : Nat} (j : Fin n) : rot j 0 = j := by
  apply Fin.ext
  simp [rot, ix, Nat.mod_eq_of_lt j.isLt]

theorem rotN {n : Nat} (j : Fin n) : rot j n = rot j 0 := by
  apply Fin.ext
  simp [rot, ix]

theorem rotNext {n : Nat} (j : Fin n) (t : Nat) :
    cycNext j.pos (rot j t) = rot j (t+1) := by
  apply Fin.ext
  simp [cycNext,rot,ix,Nat.mod_add_mod,Nat.add_assoc]

theorem rotInj {n : Nat} (j : Fin n) {s t : Nat} (hs : s<n) (ht : t<n)
    (h : rot j s = rot j t) : s=t := by
  have e := congrArg (fun x : Fin n => (n-j.val+x.val)%n) h
  have hj : n-j.val+j.val=n := by have z := j.isLt; omega
  simpa only [rot, ix, Nat.add_mod_mod, ← Nat.add_assoc, hj,
    Nat.add_mod_left, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] using e

theorem nextVal {n : Nat} (hn : 0<n) (i : Fin n) :
    (cycNext hn i).val = if i.val+1<n then i.val+1 else 0 := by
  change (i.val+1)%n = _
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · have e : i.val+1=n := by have h := i.isLt; omega
    rw [e,Nat.mod_self]

theorem nextBij {n : Nat} (hn : 0<n) : IsBijective (cycNext hn) := by
  apply full rfl
  intro i j h
  have e := congrArg Fin.val h
  rw [nextVal, nextVal] at e
  apply Fin.ext
  split at e <;> (try split at e) <;> omega

def pref (f : Nat → Fin 4) : Nat → Fin 4
  | 0 => 0
  | t+1 => X (pref f t) (f t)

abbrev Slot (n : Nat) := Fin 3 × Fin n × Fin 4

def code {n : Nat} (s : Slot n) : Fin (3*(4*n)) := block (s.1,tbPack s.2.1 s.2.2)

theorem codeInj {n : Nat} : Function.Injective (@code n) := by
  rintro ⟨c,f,x⟩ ⟨d,g,y⟩ h
  have e := blockBij.1 _ _ h
  have ec : c=d := congrArg Prod.fst e
  have ep : tbPack f x=tbPack g y := congrArg Prod.snd e
  exact Prod.ext ec (packBij.1 (f,x) (g,y) ep)

structure Bundle (n : Nat) where
  hn : 5 ≤ n
  C : Fin n → Fin n
  D : Fin n → Fin n
  hC : IsBijective C
  hD : IsBijective D
  g : Fin n → Fin 4
  h : Fin n → Fin 4

def Bundle.graph {n : Nat} (b : Bundle n) :=
  twistedBundleGraph n b.hn b.C b.D b.g b.h

def Bundle.ends {n : Nat} (b : Bundle n) (z : Slot n) : Fin (4*n) × Fin (4*n) :=
  let (c,t,x) := z
  if c=0 then (tbLocal t x).val
  else if c=1 then
    (tbPack (b.C t) x, tbPack (b.C (cycNext t.pos t)) (X x (b.g t)))
  else
    (tbPack (b.D t) x, tbPack (b.D (cycNext t.pos t)) (X x (b.h t)))

theorem Bundle.real {n : Nat} (b : Bundle n) (z : Slot n) :
    b.graph.ends (code z) = b.ends z := by
  obtain ⟨c,t,x⟩ := z
  have hn := b.hn
  have ht := t.isLt
  have hx := x.isLt
  have hd (s : Fin 3) : (code (s,t,x)).val / 4 = t.val+n*s.val := by
    rcases three s with rfl | rfl | rfl <;>
      simp [code,block,tbPack] <;> omega
  have base (s : Fin 3) :
      (⟨((code (s,t,x)).val/4)%n, Nat.mod_lt _ t.pos⟩ : Fin n) = t := by
    apply Fin.ext
    change ((code (s,t,x)).val/4)%n = t.val
    rw [hd,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
  have low (s : Fin 3) : tbLow (code (s,t,x)).val = x := by
    rcases three s with rfl | rfl | rfl <;> apply Fin.ext <;>
      simp [code,block,tbPack,tbLow] <;> omega
  have cut (s : Fin 3) : (code (s,t,x)).val = 4*t.val+x.val+(4*n)*s.val := rfl
  rcases three c with rfl | rfl | rfl
  · simp only [Bundle.graph,twistedBundleGraph,tbBundleEnds,Bundle.ends]
    rw [base 0, low 0, cut 0]
    simp only [show 4 * t.val + x.val + 4 * n * (0 : Fin 3).val < 4 * n by omega, ↓reduceIte]
  · simp only [Bundle.graph,twistedBundleGraph,tbBundleEnds,Bundle.ends]
    rw [base 1, low 1, cut 1]
    simp only [show ¬ (4 * t.val + x.val + 4 * n * (1 : Fin 3).val < 4 * n) by omega,
      show 4 * t.val + x.val + 4 * n * (1 : Fin 3).val < 2 * (4 * n) by omega, ↓reduceIte]
    exact tbLiftEq b.hn b.C b.hC b.g t x
  · simp only [Bundle.graph,twistedBundleGraph,tbBundleEnds,Bundle.ends]
    rw [base 2, low 2, cut 2]
    simp only [show ¬ (4 * t.val + x.val + 4 * n * (2 : Fin 3).val < 4 * n) by omega,
      show ¬ (4 * t.val + x.val + 4 * n * (2 : Fin 3).val < 2 * (4 * n)) by omega, ↓reduceIte]
    exact tbLiftEq b.hn b.D b.hD b.h t x

def Bundle.cap {n : Nat} (b : Bundle n) (s : Slot n) : Prop :=
  (s.1=2 ∧ s.2.1 ≠ lastV (by have h:=b.hn; omega)) ∨
  (s.1=0 ∧
    ((s.2.1=b.D (firstV (by have h:=b.hn; omega)) ∧ 2≤s.2.2.val) ∨
     (s.2.1=b.D (lastV (by have h:=b.hn; omega)) ∧ s.2.2.val<2)))

def translateRow (o r : Fin 4) : Fin 4 :=
  if r.val<2 then (if o.val<2 then r else X r 1)
  else if o.val%2=0 then r else X r 1

theorem translateEnds : ∀ o r : Fin 4,
    U (X (tbSquare r).1 o, X (tbSquare r).2 o) (tbSquare (translateRow o r)) := by
  unfold U
  decide

theorem translateDir : ∀ o r : Fin 4, (translateRow o r).val<2 ↔ r.val<2 := by decide
theorem translateInj : ∀ o r s : Fin 4, translateRow o r=translateRow o s → r=s := by decide

theorem squareI : ∀ x d : Fin 4, ∃ r : Fin 4, r.val<2 ∧
    U (X x d, X (X x 1) d) (tbSquare r) := by unfold U; decide
theorem squareJ : ∀ x d : Fin 4, ∃ r : Fin 4, 2≤r.val ∧
    U (X x d, X (X x 2) d) (tbSquare r) := by unfold U; decide

def lane (r : Fin 4) : Fin 4 :=
  if r=2 then 3 else if r=3 then 2 else r

theorem laneInj : ∀ r s : Fin 4, lane r=lane s → r=s := by decide

theorem capped {n : Nat} (b : Bundle n) :
    ∃ v : Fin (4*n) → Fin (4*n), IsBijective v ∧
      ∀ i, ∃ e : Slot n, b.cap e ∧
        U (v i,v (cycNext i.pos i)) (b.ends e) := by
  have hn := b.hn
  have hp : 0<n := by omega
  let a := pref (fun t => b.h (ix hp t))
  let pt (t : Nat) (x : Fin 4) := tbPack (b.D (ix hp t)) (X x (a t))
  let pos (r : Fin 4) (t : Fin n) := if r=0 ∨ r=2 then t.val else n-1-t.val
  let v (i : Fin (4*n)) :=
    let z := unb (a:=4) (b:=n) i
    pt (pos z.1 z.2) (lane z.1)
  have vb (r : Fin 4) (t : Fin n) : v (block (r,t)) = pt (pos r t) (lane r) := by
    simp [v]
  have pbound (r : Fin 4) (t : Fin n) : pos r t<n := by
    unfold pos
    split <;> omega
  have vinj : Function.Injective v := by
    intro i j eq
    obtain ⟨⟨r,t⟩,rfl⟩ := blockBij.2 i
    obtain ⟨⟨s,u⟩,rfl⟩ := blockBij.2 j
    rw [vb,vb] at eq
    have e := b.hD.1 _ _ (tbPackBase eq)
    have ep := congrArg Fin.val e
    change pos r t % n = pos s u % n at ep
    rw [Nat.mod_eq_of_lt (pbound ..),Nat.mod_eq_of_lt (pbound ..)] at ep
    change tbPack _ (X (lane r) (a (pos r t))) =
      tbPack _ (X (lane s) (a (pos s u))) at eq
    rw [ep] at eq
    have el := xinj _ _ _ (tbPackLabel _ eq)
    obtain rfl := laneInj r s el
    have et : t=u := by
      apply Fin.ext
      unfold pos at ep
      split at ep <;> omega
    rw [et]
  let hit (p q : Fin (4*n)) := ∃ e : Slot n, b.cap e ∧ U (p,q) (b.ends e)
  have reverse {p q} (h : hit p q) : hit q p := by
    obtain ⟨e,he,hu⟩ := h
    exact ⟨e,he,urev hu⟩
  have walk (t : Nat) (ht : t+1<n) (x : Fin 4) : hit (pt t x) (pt (t+1) x) := by
    have hh : t<n := by omega
    have ne : ix hp t ≠ lastV hp := by
      intro e
      have H := congrArg Fin.val e
      change t%n=n-1 at H
      rw [Nat.mod_eq_of_lt hh] at H
      omega
    refine ⟨(2,ix hp t,X x (a t)),Or.inl ⟨rfl,ne⟩,Or.inl ?_⟩
    have nx : cycNext hp (ix hp t)=ix hp (t+1) := by
      apply Fin.ext
      simp [ix,cycNext,Nat.mod_add_mod]
    simp [Bundle.ends,pt,a,pref,nx,xassoc]
  have atU (x : Fin 4) : hit (pt 0 x) (pt 0 (X x 2)) := by
    obtain ⟨r,hr,he⟩ := squareJ x (a 0)
    have h0 : ix hp 0=firstV hp := Fin.ext (Nat.zero_mod n)
    refine ⟨(0,b.D (ix hp 0),r),Or.inr ⟨rfl,Or.inl ⟨congrArg b.D h0,hr⟩⟩,?_⟩
    exact umap (tbPack (b.D (ix hp 0))) he
  have atV (x : Fin 4) : hit (pt (n-1) x) (pt (n-1) (X x 1)) := by
    obtain ⟨r,hr,he⟩ := squareI x (a (n-1))
    have hl : ix hp (n-1)=lastV hp := Fin.ext (Nat.mod_eq_of_lt (by omega))
    refine ⟨(0,b.D (ix hp (n-1)),r),Or.inr ⟨rfl,Or.inr ⟨congrArg b.D hl,hr⟩⟩,?_⟩
    exact umap (tbPack (b.D (ix hp (n-1)))) he
  refine ⟨v,full rfl v vinj,?_⟩
  intro i
  obtain ⟨⟨r,t⟩,rfl⟩ := blockBij.2 i
  change hit (v (block (r,t))) (v (cycNext _ (block (r,t))))
  by_cases ht : t.val+1<n
  · let u : Fin n := ⟨t.val+1,ht⟩
    have nx : cycNext (by omega : 0<4*n) (block (r,t))=block (r,u) := by
      apply Fin.ext
      rw [nextVal]
      have hu := (block (r,u)).isLt
      change t.val+1+n*r.val<4*n at hu
      change (if t.val+n*r.val+1<4*n then t.val+n*r.val+1 else 0)=t.val+1+n*r.val
      split <;> omega
    rw [nx,vb,vb]
    by_cases hr : r=0 ∨ r=2
    · simpa only [pos,ite_eq_left hr,u] using walk t.val ht (lane r)
    · have e : n-2-t.val+1=n-1-t.val := by omega
      have f : n-1-(t.val+1)=n-2-t.val := by omega
      simpa only [pos,ite_eq_right hr,u,f,e] using
        reverse (walk (n-2-t.val) (by omega) (lane r))
  · have et : t.val=n-1 := by omega
    have nx : cycNext (by omega : 0<4*n) (block (r,t))=
        block (cycNext (by decide : 0<4) r,firstV hp) := by
      apply Fin.ext
      rw [nextVal]
      have h31 : ((3 : Fin 4).val + 1) % 4 = 0 := rfl
      rcases four r with rfl | rfl | rfl | rfl <;>
        simp [block,firstV,cycNext,et,h31] <;> (try split) <;> omega
    rw [nx,vb,vb]
    have hx01 : X 0 1 = 1 := by decide
    have hx12 : X 1 2 = 3 := by decide
    have hx31 : X 3 1 = 2 := by decide
    have hx22 : X 2 2 = 0 := by decide
    have hc3 : cycNext (by decide : 0 < 4) 3 = 0 := rfl
    rcases four r with rfl | rfl | rfl | rfl
    · simpa [pos,firstV,lane,cycNext,et,hx01] using atV 0
    · simpa [pos,firstV,lane,cycNext,et,hx12] using atU 1
    · simpa [pos,firstV,lane,cycNext,et,hx31] using atV 3
    · simpa [pos,firstV,lane,hc3,et,hx22] using atU 2

inductive Part (k l : Nat) where
  | link (x : Fin 4)
  | localEdge (f : Fin (k+l)) (r : Fin 4)
  | forward (t : Fin k) (x : Fin 4)
  | backward (t : Fin l) (x : Fin 4)

def Part.key {k l : Nat} : Part k l → Nat
  | .link x => x.val
  | .localEdge f r => (if f.val<2 then 4 else 4*f.val)+r.val
  | .forward t x => 4*(k+l)+4*t.val+x.val
  | .backward t x => 4*(k+l)+4*k+4*t.val+x.val

def Part.legal {k l : Nat} : Part k l → Prop
  | .localEdge f r => (f.val=0 → r.val<2) ∧ (f.val=1 → 2≤r.val)
  | _ => True

def Part.ends {k l : Nat} (hk : 1≤k) (hl : 1≤l) (hn : 5≤k+l)
    (p q : Fin 4) : Part k l → Fin (4*(k+l)) × Fin (4*(k+l))
  | .link x => (tbPack (⟨0,by omega⟩ : Fin (k+l)) x,tbPack (⟨1,by omega⟩ : Fin (k+l)) x)
  | .localEdge f r => (tbLocal f r).val
  | .forward t x =>
    (tbArc (k+l) 2 k t.val p x (by omega) (by decide) (by omega) t.isLt).val
  | .backward t x =>
    (tbArc (k+l) (k+1) l t.val q x (by omega) (by omega) (by omega) t.isLt).val

theorem parts {k l : Nat} (hk : 1≤k) (hl : 1≤l) (hn : 5≤k+l) (p q : Fin 4)
    (e : Fin (2*(4*(k+l)))) :
    ∃ z : Part k l, z.legal ∧ z.key=e.val ∧
      (FGraphAlg k l p.val q.val hk hl hn p.isLt q.isLt).ends e = z.ends hk hl hn p q := by
  have he := e.isLt
  change ∃ z : Part k l, z.legal ∧ z.key=e.val ∧
    (tbAlgEnds k l p q hk hl hn e).val=z.ends hk hl hn p q
  unfold tbAlgEnds
  dsimp only
  by_cases h4 : e.val<4
  · exact ⟨.link (tbLow e.val), trivial, Nat.mod_eq_of_lt h4, by simp [h4,Part.ends,tbCross]⟩
  by_cases h6 : e.val<6
  · refine ⟨.localEdge ⟨0,by omega⟩ (tbLow e.val),?_,?_,?_⟩
    · change (0=0 → e.val%4<2) ∧ (0=1 → 2≤e.val%4)
      omega
    · change (if (0:Nat)<2 then 4 else 0)+e.val%4=e.val
      simp only [show (0:Nat)<2 by decide, ↓reduceIte]; omega
    · simp [h4,h6,Part.ends]
  by_cases h8 : e.val<8
  · refine ⟨.localEdge ⟨1,by omega⟩ (tbLow e.val),?_,?_,?_⟩
    · change (1=0 → e.val%4<2) ∧ (1=1 → 2≤e.val%4)
      omega
    · change (if (1:Nat)<2 then 4 else 4)+e.val%4=e.val
      simp only [show (1:Nat)<2 by decide, ↓reduceIte]; omega
    · simp [h4,h6,h8,Part.ends]
  by_cases hi : e.val<4*(k+l)
  · refine ⟨.localEdge ⟨e.val/4,by omega⟩ (tbLow e.val),?_,?_,?_⟩
    · change (e.val/4=0 → e.val%4<2) ∧ (e.val/4=1 → 2≤e.val%4)
      omega
    · change (if e.val/4<2 then 4 else 4*(e.val/4))+e.val%4=e.val
      split <;> omega
    · simp [h4,h6,h8,hi,Part.ends]
  by_cases ha : e.val<4*(k+l)+4*k
  · refine ⟨.forward ⟨(e.val-4*(k+l))/4,by omega⟩ (tbLow e.val),trivial,?_,?_⟩
    · change 4*(k+l)+4*((e.val-4*(k+l))/4)+e.val%4=e.val
      omega
    · simp [h4,h6,h8,hi,ha,Part.ends]
  · refine ⟨.backward ⟨(e.val-(4*(k+l)+4*k))/4,by omega⟩ (tbLow e.val),trivial,?_,?_⟩
    · change 4*(k+l)+4*k+4*((e.val-(4*(k+l)+4*k))/4)+e.val%4=e.val
      omega
    · simp [h4,h6,h8,hi,ha,Part.ends]

def node (s m t : Nat) := if t=0 then 0 else if t=m then 1 else s+(t-1)

theorem arcMap {n s m t v : Nat} (d x : Fin 4)
    (hn : 2≤n) (hs : 2≤s) (hb : s+(m-1)≤n) (ht : t<m)
    (f : Nat → Fin 4 → Fin v) :
    mpair (rect (fun (i : Fin n) y => f i.val y)) (tbArc n s m t d x hn hs hb ht).val =
    (f (node s m t) x, f (node s m (t+1)) (if t+1=m then X x d else x)) := by
  unfold tbArc tbCross mpair node
  dsimp only
  rw [rectPack, rectPack]
  apply Prod.ext
  · by_cases h0 : t = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, show t ≠ m by omega, ↓reduceIte]
  · by_cases hm : t + 1 = m
    · have hm0 : m ≠ 0 := by omega
      simp only [hm, hm0, ↓reduceIte, X]
    · simp only [hm, show ¬ t + 1 = 0 by omega, show t + 1 - 1 = t by omega, ↓reduceIte]

def ord (n k f : Nat) :=
  if f=0 then 0 else if f=1 then k else if f≤k then f-1 else n-(f-k)

def origin (k : Nat) (d : Fin 4) (a b : Nat → Fin 4) (f : Nat) :=
  if f=0 then 0 else if f=1 then d else if f≤k then a (f-1) else b (f-k)

theorem terminal (a : Nat → Fin 4) (d x : Fin 4) (t m : Nat) :
    X (if t=m then X x (X (a m) d) else x) (if t=m then d else a t) = X x (a t) := by
  by_cases h : t=m
  · subst t
    simpa only [↓reduceIte] using xtip x (a m) d
  · simp [h]

theorem stepInj {n : Nat} {α : Type} (hn : 3≤n) (v : Fin n → Fin n)
    (hv : IsBijective v) (s : Fin n → α) (ends : α → Fin n × Fin n)
    (h : ∀ i, U (v i,v (cycNext i.pos i)) (ends (s i))) : Function.Injective s := by
  intro i j he
  have hj := h j
  rw [← he] at hj
  rcases usame.mp (utrans (h i) (usym hj)) with ⟨ha,_⟩ | ⟨ha,hb⟩
  · exact hv.1 _ _ ha
  · have a := congrArg Fin.val (hv.1 _ _ ha)
    have b := congrArg Fin.val (hv.1 _ _ hb)
    rw [nextVal] at a b
    split at a <;> split at b <;> omega

theorem twoUnique {n : Nat} {G : EdgeIdGraph n (2*n)} (w : EdgeIdTwoDecomp G)
    (c d : Fin 2) (i j : Fin n) (e : w.edges c i=w.edges d j) : c=d ∧ i=j := by
  by_cases h : c=d
  · subst d
    exact ⟨rfl,(w.is_ham c).edges_inj e⟩
  · rcases two c with rfl | rfl <;> rcases two d with rfl | rfl
    · contradiction
    · exact False.elim (w.edge_disjoint _ _ e)
    · exact False.elim (w.edge_disjoint _ _ e.symm)
    · contradiction

theorem attach {n : Nat} (b : Bundle n) {G : EdgeIdGraph (4*n) (2*(4*n))}
    (w : EdgeIdTwoDecomp G) (f : Fin (4*n) → Fin (4*n)) (hf : IsBijective f)
    (e : Fin (2*(4*n)) → Slot n) (he : Function.Injective e)
    (hr : ∀ t, ¬ b.cap (e t))
    (hend : ∀ t, U (mpair f (G.ends t)) (b.ends (e t))) :
    HasEdgeIdThreeDecomp b.graph := by
  obtain ⟨v,hv,hcap⟩ := capped b
  let s i := Classical.choose (hcap i)
  have sc i : b.cap (s i) := (Classical.choose_spec (hcap i)).1
  have se i : U (v i,v (cycNext i.pos i)) (b.ends (s i)) :=
    (Classical.choose_spec (hcap i)).2
  have si := stepInj w.n_ge_three v hv s b.ends se
  let V (c : Fin 3) (i : Fin (4*n)) :=
    if hc : c.val<2 then f (w.verts ⟨c.val,hc⟩ i) else v i
  let E (c : Fin 3) (i : Fin (4*n)) :=
    if hc : c.val<2 then e (w.edges ⟨c.val,hc⟩ i) else s i
  have unique (c d : Fin 3) (i j : Fin (4*n)) (hh : E c i=E d j) : c=d ∧ i=j := by
    by_cases hc : c.val<2 <;> by_cases hd : d.val<2
    · simp only [E,dite_eq_left hc,dite_eq_left hd] at hh
      have z := twoUnique w _ _ i j (he hh)
      have hv : (⟨c.val, hc⟩ : Fin 2).val = (⟨d.val, hd⟩ : Fin 2).val := congrArg Fin.val z.1
      exact ⟨Fin.ext hv, z.2⟩
    · simp only [E,dite_eq_left hc,dite_eq_right hd] at hh
      exact False.elim (hr _ (hh ▸ sc j))
    · simp only [E,dite_eq_right hc,dite_eq_left hd] at hh
      exact False.elim (hr _ (hh ▸ sc i))
    · simp only [E,dite_eq_right hc,dite_eq_right hd] at hh
      exact ⟨Fin.ext (by omega),si hh⟩
  let allEdges (t : Fin (3*(4*n))) := code (E (unb t).1 (unb t).2)
  have ai : Function.Injective allEdges := by
    intro x y hh
    have h := unique _ _ _ _ (codeInj hh)
    have z : unb x=unb y := Prod.ext h.1 h.2
    simpa using congrArg (@block 3 (4*n)) z
  refine ⟨{ n_ge_three := w.n_ge_three
            verts := V
            edges := fun c i => code (E c i)
            is_ham := ?_
            edge_disjoint := fun c d h i j eq => h (unique _ _ _ _ (codeInj eq)).1
            edge_cover := ?_ }⟩
  · intro c
    refine ⟨w.n_ge_three,?_,fun {i j} eq => (unique _ _ _ _ (codeInj eq)).2,?_⟩
    · by_cases hc : c.val<2
      · simpa only [V,dite_eq_left hc] using
          IsBijective.comp hf (w.is_ham ⟨c.val,hc⟩).verts_bij
      · simpa only [V,dite_eq_right hc] using hv
    · intro i
      have hpos4 : 0 < 4 * n := Nat.lt_of_lt_of_le (by decide : 0 < 3) w.n_ge_three
      apply (usame (p := (V c i, V c (cycNext hpos4 i))) (q := b.graph.ends (code (E c i)))).mp
      rw [b.real]
      by_cases hc : c.val<2
      · simp only [V,E,dite_eq_left hc]
        exact utrans (umap f ((usame (p := (w.verts ⟨c.val,hc⟩ i, w.verts ⟨c.val,hc⟩ (cycNext hpos4 i))) (q := G.ends (w.edges ⟨c.val,hc⟩ i))).mpr ((w.is_ham ⟨c.val,hc⟩).step_ends i))) (hend _)
      · simpa only [V,E,dite_eq_right hc] using se i
  · intro z
    obtain ⟨t,ht⟩ := (full rfl allEdges ai).2 z
    exact ⟨(unb t).1,(unb t).2,ht⟩

theorem normal {k l : Nat} (hk : 1≤k) (hl : 1≤l) (b : Bundle (k+l))
    (j : Fin (k+l)) (hU : b.C (rot j 0)=b.D (firstV j.pos))
    (hV : b.C (rot j k)=b.D (lastV j.pos)) (hfgraph : FGraphAllProp) :
    HasEdgeIdThreeDecomp b.graph := by
  let n := k+l
  have hn : 5≤k+l := b.hn
  let d := b.h (lastV j.pos)
  let a := pref (fun t => b.g (rot j t))
  let z := pref (fun t => b.g (rot j (n-1-t)))
  let p := X (a k) d
  let q := X (z l) d
  let base (f : Nat) := b.C (rot j (ord n k f))
  let o := origin k d a z
  let coord (f : Nat) (x : Fin 4) := tbPack (base f) (X x (o f))
  let v := rect (fun (f : Fin (k+l)) x => coord f.val x)
  have h0 : base 0=b.D (firstV j.pos) := hU
  have h1 : base 1=b.D (lastV j.pos) := hV
  have ob (f : Fin (k+l)) : ord n k f.val < k+l := by
    have hf := f.isLt
    unfold ord n
    split <;> (try split) <;> (try split) <;> omega
  have bi (f g : Fin (k+l)) (h : base f.val=base g.val) : f=g := by
    have hf := f.isLt; have hg := g.isLt
    have eq := rotInj j (ob f) (ob g) (b.hC.1 _ _ h)
    unfold ord n at eq
    apply Fin.ext
    split at eq <;> (try split at eq) <;> (try split at eq) <;> (try split at eq) <;> (try split at eq) <;> (try split at eq) <;> omega
  have vi : Function.Injective v := by
    intro u w eq
    obtain ⟨⟨f,x⟩,rfl⟩ := packBij.2 u
    obtain ⟨⟨g,y⟩,rfl⟩ := packBij.2 w
    simp only [v,rectPack,coord] at eq
    obtain rfl := bi f g (tbPackBase eq)
    obtain rfl := xinj x y _ (tbPackLabel _ eq)
    rfl
  have fore (t : Nat) (ht : t≤k) (x : Fin 4) :
      coord (node 2 k t) x =
        tbPack (b.C (rot j t)) (X x (if t=k then d else a t)) := by
    by_cases h : t=0
    · subst t
      have h0k : ¬ (0 = k) := by omega
      simp only [coord,base,ord,o,origin,node,a,pref,h0k,↓reduceIte]
    by_cases e : t=k
    · subst t
      have h10 : ¬ ((1:Nat) = 0) := by decide
      simp only [coord,base,ord,o,origin,node,h,h10,↓reduceIte]
    have h1 : ¬ (2 + (t - 1) = 0) := by omega
    have h2 : ¬ (2 + (t - 1) = 1) := by omega
    have h3 : 2 + (t - 1) ≤ k := by omega
    have hi : 2 + (t - 1) - 1 = t := by omega
    simp only [coord,base,ord,o,origin,node,h,e,h1,h2,h3,hi,↓reduceIte]
  have back (t : Nat) (ht : t≤l) (x : Fin 4) :
      coord (node (k+1) l t) x =
        tbPack (b.C (rot j (n-t))) (X x (if t=l then d else z t)) := by
    by_cases h : t=0
    · subst t
      have h0l : ¬ (0 = l) := by omega
      simp only [coord,base,ord,o,origin,node,z,pref,h0l,Nat.sub_zero,↓reduceIte]
      rw [show rot j n = rot j 0 from rotN j]
    by_cases e : t=l
    · subst t
      have h10 : ¬ ((1:Nat) = 0) := by decide
      have hsub : n - l = k := by dsimp [n]; omega
      simp only [coord,base,ord,o,origin,node,h,h10,hsub,↓reduceIte]
    have h1 : ¬ (k + 1 + (t - 1) = 0) := by omega
    have h2 : ¬ (k + 1 + (t - 1) = 1) := by omega
    have h3 : ¬ (k + 1 + (t - 1) ≤ k) := by omega
    have hi : k + 1 + (t - 1) - k = t := by omega
    simp only [coord,base,ord,o,origin,node,h,e,h1,h2,h3,hi,↓reduceIte]
  let put : Part k l → Slot (k+l)
    | .link x => (2,lastV j.pos,X x d)
    | .localEdge f r => (0,base f.val,translateRow (o f.val) r)
    | .forward t x => (1,rot j t.val,X x (a t.val))
    | .backward t x => (1,rot j (n-1-t.val),X x (z (t.val+1)))
  have ii (u v : Fin k) (h : rot j u.val=rot j v.val) : u=v :=
    Fin.ext (rotInj j (by omega) (by omega) h)
  have rr (u v : Fin l) (h : rot j (n-1-u.val)=rot j (n-1-v.val)) : u=v := by
    have e := rotInj j (s:=n-1-u.val) (t:=n-1-v.val)
      (by dsimp [n]; omega) (by dsimp [n]; omega) h
    apply Fin.ext
    dsimp [n] at e
    omega
  have ir (u : Fin k) (v : Fin l) : rot j u.val≠rot j (n-1-v.val) := by
    intro h
    have e := rotInj j (s:=u.val) (t:=n-1-v.val) (by omega) (by dsimp [n]; omega) h
    dsimp [n] at e
    omega
  have pi : Function.Injective put := by
    intro s t he
    cases s <;> cases t <;> simp [put] at he <;>
      grind [xinj, translateInj]
  have notCap (s : Part k l) (hs : s.legal) : ¬ b.cap (put s) := by
    cases s with
    | link x => simp [Bundle.cap,put]
    | forward t x => simp [Bundle.cap,put]
    | backward t x => simp [Bundle.cap,put]
    | localEdge f r =>
      intro H
      have e0 (e : base f.val=b.D (firstV j.pos)) : f.val=0 :=
        congrArg Fin.val (bi f ⟨0,by omega⟩ (e.trans h0.symm))
      have e1 (e : base f.val=b.D (lastV j.pos)) : f.val=1 :=
        congrArg Fin.val (bi f ⟨1,by omega⟩ (e.trans h1.symm))
      change (f.val=0 → r.val<2) ∧ (f.val=1 → 2≤r.val) at hs
      simp only [Bundle.cap,put] at H
      rcases H with ⟨h,_⟩ | ⟨_,⟨h,hr⟩ | ⟨h,hr⟩⟩
      · contradiction
      · have e := (translateDir (o f.val) r).2 (hs.1 (e0 h))
        omega
      · have e := (translateDir (o f.val) r).1 hr
        have h' := hs.2 (e1 h)
        omega
  have matchEnds (s : Part k l) :
      U (mpair v (s.ends hk hl hn p q)) (b.ends (put s)) := by
    cases s with
    | link x =>
      apply Or.inr
      have nx : cycNext j.pos (lastV j.pos)=firstV j.pos := by
        apply Fin.ext
        rw [nextVal]
        simp (disch := omega) [lastV,firstV]
      simp [Part.ends,put,Bundle.ends,mpair,v,coord,h0,h1,o,origin,nx,xzero,xundo,d,
        Prod.swap]
    | localEdge f r =>
      simpa only [Part.ends,tbLocal,mpair,v,rectPack,coord,put,Bundle.ends,
        ite_true] using umap (tbPack (base f.val)) (translateEnds (o f.val) r)
    | forward t x =>
      apply Or.inl
      change mpair (rect (fun (i : Fin (k+l)) y => coord i.val y))
        (tbArc (k+l) 2 k t.val p x _ _ _ _).val=_
      rw [arcMap,fore _ (Nat.le_of_lt t.isLt),fore _ t.isLt]
      have nt : t.val≠k := Nat.ne_of_lt t.isLt
      simp only [ite_eq_right nt,p,terminal,put,Bundle.ends]
      simp [rotNext,a,pref,xassoc]
    | backward t x =>
      apply Or.inr
      change mpair (rect (fun (i : Fin (k+l)) y => coord i.val y))
        (tbArc (k+l) (k+1) l t.val q x _ _ _ _).val=_
      rw [arcMap,back _ (Nat.le_of_lt t.isLt),back _ t.isLt]
      have nt : t.val≠l := Nat.ne_of_lt t.isLt
      have hA : n-1-t.val+1=n-t.val := by dsimp [n]; omega
      have hB : n-(t.val+1)=n-1-t.val := by omega
      simp only [ite_eq_right nt,q,terminal,put,Bundle.ends]
      simp [Prod.swap,rotNext,hA,hB,z,pref,xback]
  obtain ⟨w⟩ := hfgraph k l p.val q.val hk hl hn p.isLt q.isLt
  let read e := Classical.choose (parts hk hl hn p q e)
  have spec e := Classical.choose_spec (parts hk hl hn p q e)
  apply attach b w v (full rfl v vi) (fun e => put (read e))
  · intro u v he
    have hh := congrArg Part.key (pi he)
    exact Fin.ext ((spec u).2.1.symm.trans (hh.trans (spec v).2.1))
  · intro e
    exact notCap _ (spec e).1
  · intro e
    rw [(spec e).2.2]
    exact matchEnds _

end
end TwoInv

open TwoInv

theorem lemma_twisted_c4_bundle_from (hfgraph : FGraphAllProp)
    (N : Nat) (hN : 5 ≤ N) (C D : Fin N → Fin N) (hC : IsBijective C)
    (hD : IsBijective D) (gC gD : Fin N → Fin 4) :
    HasEdgeIdThreeDecomp (twistedBundleGraph N hN C D gC gD) := by
  have hp : 0<N := by omega
  obtain ⟨j,hj⟩ := hC.2 (D (firstV hp))
  have rb := full rfl (fun t : Fin N => rot j t.val)
    (fun {s t} h => Fin.ext (rotInj j s.isLt t.isLt h))
  obtain ⟨w,hw⟩ := (IsBijective.comp hC rb).2 (D (lastV hp))
  have hu : C (rot j 0)=D (firstV hp) := (congrArg C (rot0 j)).trans hj
  have hk : 1≤w.val := by
    by_cases h : w.val=0
    · change C (rot j w.val)=D (lastV hp) at hw
      rw [h,hu] at hw
      have bad := congrArg Fin.val (hD.1 _ _ hw)
      change 0=N-1 at bad
      omega
    · omega
  have assemble (k l : Nat) (eq : k+l=N) (h₁ : 1≤k) (h₂ : 1≤l)
      (h : C (rot j k)=D (lastV hp)) :
      HasEdgeIdThreeDecomp (twistedBundleGraph N hN C D gC gD) := by
    subst N
    exact normal h₁ h₂ ⟨hN,C,D,hC,hD,gC,gD⟩ j hu h hfgraph
  exact assemble w.val (N-w.val) (by have h:=w.isLt; omega) hk (by have h:=w.isLt; omega) hw

namespace TwoInv

noncomputable section

local instance (A : FinAbelianGroup) : Std.Associative A.add := ⟨A.add_assoc⟩
local instance (A : FinAbelianGroup) : Std.Commutative A.add := ⟨A.add_comm⟩

theorem undo (A : FinAbelianGroup) (v a : Fin A.order) :
    A.add (A.add v a) (A.neg a)=v := by rw [A.add_assoc,A.add_right_neg,A.add_zero]

theorem undo' (A : FinAbelianGroup) (v a : Fin A.order) :
    A.add (A.add v (A.neg a)) a=v := by rw [A.add_assoc,A.add_left_neg,A.add_zero]

structure Directions (A : FinAbelianGroup) (S : SixRegCayley A) where
  i : Fin A.order
  j : Fin A.order
  a : Fin A.order
  b : Fin A.order
  hi : A.IsInvolution i
  hj : A.IsInvolution j
  distinct : i≠j
  ha : A.add a a≠A.zero
  hb : A.add b b≠A.zero
  namedA : ∃ t, S.gens t=a
  namedB : ∃ t, S.gens t=b
  mem : ∀ r, S.gens r=i ∨ S.gens r=j ∨ S.gens r=a ∨ S.gens r=A.neg a ∨
    S.gens r=b ∨ S.gens r=A.neg b

theorem sixExhaust (i j a c b d : Fin 6)
    (hij : i≠j) (hai : a≠i) (haj : a≠j) (hci : c≠i) (hcj : c≠j) (hca : c≠a)
    (hbi : b≠i) (hbj : b≠j) (hba : b≠a) (hbc : b≠c)
    (hdi : d≠i) (hdj : d≠j) (hda : d≠a) (hdc : d≠c) (hdb : d≠b)
    (t : Fin 6) : t=i ∨ t=j ∨ t=a ∨ t=c ∨ t=b ∨ t=d := by
  by_cases h1 : t = i; · exact Or.inl h1
  by_cases h2 : t = j; · exact Or.inr (Or.inl h2)
  by_cases h3 : t = a; · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : t = c; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  by_cases h5 : t = b; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  by_cases h6 : t = d; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
  exfalso
  let f : Fin 7 → Fin 6 := fun k =>
    match k.val with
    | 0 => i | 1 => j | 2 => a | 3 => c | 4 => b | 5 => d | _ => t
  have fin7 : ∀ k : Fin 7, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by decide
  have hf : Function.Injective f := by
    intro x y hxy
    rcases fin7 x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin7 y with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | exact False.elim (hij hxy) | exact False.elim (hij hxy.symm)
    | exact False.elim (hai hxy) | exact False.elim (hai hxy.symm)
    | exact False.elim (haj hxy) | exact False.elim (haj hxy.symm)
    | exact False.elim (hci hxy) | exact False.elim (hci hxy.symm)
    | exact False.elim (hcj hxy) | exact False.elim (hcj hxy.symm)
    | exact False.elim (hca hxy) | exact False.elim (hca hxy.symm)
    | exact False.elim (hbi hxy) | exact False.elim (hbi hxy.symm)
    | exact False.elim (hbj hxy) | exact False.elim (hbj hxy.symm)
    | exact False.elim (hba hxy) | exact False.elim (hba hxy.symm)
    | exact False.elim (hbc hxy) | exact False.elim (hbc hxy.symm)
    | exact False.elim (hdi hxy) | exact False.elim (hdi hxy.symm)
    | exact False.elim (hdj hxy) | exact False.elim (hdj hxy.symm)
    | exact False.elim (hda hxy) | exact False.elim (hda hxy.symm)
    | exact False.elim (hdc hxy) | exact False.elim (hdc hxy.symm)
    | exact False.elim (hdb hxy) | exact False.elim (hdb hxy.symm)
    | exact False.elim (h1 hxy) | exact False.elim (h1 hxy.symm)
    | exact False.elim (h2 hxy) | exact False.elim (h2 hxy.symm)
    | exact False.elim (h3 hxy) | exact False.elim (h3 hxy.symm)
    | exact False.elim (h4 hxy) | exact False.elim (h4 hxy.symm)
    | exact False.elim (h5 hxy) | exact False.elim (h5 hxy.symm)
    | exact False.elim (h6 hxy) | exact False.elim (h6 hxy.symm)
  have hle := bound f hf
  omega

theorem getDirs (A : FinAbelianGroup) (S : SixRegCayley A) (i j : Fin 6) (hij : i≠j)
    (hi : A.IsInvolution (S.gens i)) (hj : A.IsInvolution (S.gens j))
    (rest : ∀ r : Fin 6, r≠i → r≠j → ¬ A.IsInvolution (S.gens r)) :
    Nonempty (Directions A S) := by
  let s r := Classical.choose (S.gens_neg_closed r)
  have hs r : A.neg (S.gens r)=S.gens (s r) := Classical.choose_spec (S.gens_neg_closed r)
  have ss r : s (s r)=r := S.gens_inj (by rw [← hs,← hs,A.neg_neg])
  have si : s i=i := S.gens_inj ((hs i).symm.trans ((A.isInvolution_iff_neg _).mp hi).2)
  have sj : s j=j := S.gens_inj ((hs j).symm.trans ((A.isInvolution_iff_neg _).mp hj).2)
  have other : ∀ x y u v : Fin 6, ∃ r : Fin 6, r≠x ∧ r≠y ∧ r≠u ∧ r≠v := by decide
  obtain ⟨a,ai,aj,_,_⟩ := other i j i j
  obtain ⟨b,bi,bj,ba,bc⟩ := other i j a (s a)
  have nf (r : Fin 6) (ri : r≠i) (rj : r≠j) : s r≠r := by
    intro e
    exact rest r ri rj ((A.isInvolution_iff_neg _).mpr
      ⟨S.gens_ne_zero r,(hs r).trans (congrArg S.gens e)⟩)
  have na := nf a ai aj
  have nb := nf b bi bj
  have sinj : Function.Injective s := fun x y h => (ss x).symm.trans ((congrArg s h).trans (ss y))
  have ex := sixExhaust i j a (s a) b (s b) hij ai aj
    (fun h => ai (sinj (h.trans si.symm)))
    (fun h => aj (sinj (h.trans sj.symm)))
    na bi bj ba bc
    (fun h => bi (sinj (h.trans si.symm)))
    (fun h => bj (sinj (h.trans sj.symm)))
    (fun h => bc (sinj (h.trans (ss a).symm)))
    (fun h => ba (sinj h))
    nb
  refine ⟨⟨S.gens i,S.gens j,S.gens a,S.gens b,hi,hj,fun h => hij (S.gens_inj h),
    fun h => rest a ai aj ⟨S.gens_ne_zero a,h⟩,fun h => rest b bi bj ⟨S.gens_ne_zero b,h⟩,
    ⟨a,rfl⟩,⟨b,rfl⟩,?_⟩⟩
  intro r
  rcases ex r with h | h | h | h | h | h <;> subst r <;> grind

structure Plane (A : FinAbelianGroup) where
  e : Fin 4 → Fin A.order
  z : e 0=A.zero
  mix : ∀ x y, e (X x y)=A.add (e x) (e y)
  inj : Function.Injective e

def bitVal (A : FinAbelianGroup) (v : Fin A.order) (b : Bool) := if b then v else A.zero
def lo (x : Fin 4) : Bool := x.val%2==1
def hiBit (x : Fin 4) : Bool := decide (2≤x.val)

theorem planeFor {A : FinAbelianGroup} {S : SixRegCayley A} (g : Directions A S) :
    ∃ K : Plane A, K.e 1=g.i ∧ K.e 2=g.j := by
  let e (x : Fin 4) := A.add (bitVal A g.i (lo x)) (bitVal A g.j (hiBit x))
  have ez : e 0=A.zero := A.zero_add _
  have ei : e 1=g.i := A.add_zero _
  have ej : e 2=g.j := A.zero_add _
  have ea : e 3=A.add g.i g.j := rfl
  have low : ∀ x y : Fin 4, lo (X x y)=(lo x ^^ lo y) := by decide
  have high : ∀ x y : Fin 4, hiBit (X x y)=(hiBit x ^^ hiBit y) := by decide
  have bit (v : Fin A.order) (h : A.IsInvolution v) (p q : Bool) :
      bitVal A v (p ^^ q)=A.add (bitVal A v p) (bitVal A v q) := by
    cases p <;> cases q <;> simp [bitVal,h.2,A.zero_add,A.add_zero]
  have mix (x y : Fin 4) : e (X x y)=A.add (e x) (e y) := by
    simp only [e,low,high,bit g.i g.hi,bit g.j g.hj]
    ac_rfl
  have ker (x : Fin 4) (h : e x=A.zero) : x=0 := by
    rcases four x with rfl | rfl | rfl | rfl
    · rfl
    · exact False.elim (g.hi.1 (ei.symm.trans h))
    · exact False.elim (g.hj.1 (ej.symm.trans h))
    · exact False.elim (g.distinct (A.add_left_cancel (g.hi.2.trans (ea.symm.trans h).symm)))
  refine ⟨⟨e,ez,mix,?_⟩,ei,ej⟩
  intro x y h
  have zz : e (X x y)=A.zero := by rw [mix,h,← mix,xself,ez]
  have ex := ker _ zz
  have hh := congrArg (fun t => X t y) ex
  simpa only [xundo,zerox] using hh

theorem classes {m : Nat} (R : Fin m → Fin m → Prop) (h : Equivalence R) :
    ∃ (n : Nat) (π : Fin m → Fin n) (rep : Fin n → Fin m),
      (∀ t, π (rep t)=t) ∧ ∀ x y, π x=π y ↔ R x y := by
  classical
  let sel (x : Fin m) := Classical.choose (show ∃ t, R x t from ⟨x,h.refl _⟩)
  have rel x : R x (sel x) := Classical.choose_spec (show ∃ t, R x t from ⟨x,h.refl _⟩)
  have pick {P Q : Fin m → Prop} (e : P=Q) (a : ∃ x,P x) (b : ∃ x,Q x) :
      Classical.choose a=Classical.choose b := by cases e; rfl
  have const {x y} (r : R x y) : sel x=sel y :=
    pick (funext fun t => propext ⟨h.trans (h.symm r),h.trans r⟩) _ _
  have fixed x : sel (sel x)=sel x := (const (rel x)).symm
  let xs := (List.finRange m).filter (fun t => decide (sel t=t))
  have mem (x : Fin m) : x∈xs ↔ sel x=x := by simp [xs,List.mem_finRange]
  have nd : xs.Nodup := List.Pairwise.filter _ (List.nodup_finRange m)
  let π (x : Fin m) : Fin xs.length :=
    ⟨xs.idxOf (sel x),List.idxOf_lt_length_iff.mpr ((mem _).mpr (fixed x))⟩
  let rep (t : Fin xs.length) : Fin m := xs[t.val]
  have rp x : rep (π x)=sel x := List.getElem_idxOf (π x).isLt
  have ri : Function.Injective rep := by
    intro u v e
    exact Fin.ext (nd.eq_of_getElem_eq u.isLt v.isLt e)
  refine ⟨xs.length,π,rep,?_,?_⟩
  · intro t
    apply ri
    exact (rp _).trans ((mem _).mp (List.getElem_mem t.isLt))
  · intro x y
    constructor
    · intro e
      have eq : sel x=sel y := (rp x).symm.trans ((congrArg rep e).trans (rp y))
      exact h.trans (rel x) (eq.symm ▸ h.symm (rel y))
    · intro r
      apply ri
      rw [rp,rp,const r]

structure Fibre (A : FinAbelianGroup) (K : Plane A) where
  B : FinAbelianGroup
  π : Fin A.order → Fin B.order
  rep : Fin B.order → Fin A.order
  section_eq : ∀ t, π (rep t)=t
  zero : π A.zero=B.zero
  plus : ∀ u v, π (A.add u v)=B.add (π u) (π v)
  minus : ∀ u, π (A.neg u)=B.neg (π u)
  same : ∀ x y, π x=π y ↔ ∃ z, A.add x (K.e z)=y

theorem quotient (A : FinAbelianGroup) (K : Plane A) : Nonempty (Fibre A K) := by
  let R (u v : Fin A.order) := ∃ x, A.add u (K.e x)=v
  have cancel (x : Fin 4) : A.add (K.e x) (K.e x)=A.zero := by rw [← K.mix,xself,K.z]
  have selfNeg (x : Fin 4) : A.neg (K.e x)=K.e x :=
    A.add_left_cancel ((A.add_right_neg _).trans (cancel x).symm)
  have re : Equivalence R := by
    constructor
    · intro x
      exact ⟨0,by rw [K.z,A.add_zero]⟩
    · rintro x y ⟨a,rfl⟩
      exact ⟨a,by rw [A.add_assoc,cancel,A.add_zero]⟩
    · rintro x y z ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨X a b,by rw [K.mix,A.add_assoc]⟩
  obtain ⟨n,π,rep,sec,eq⟩ := classes R re
  have onto (t : Fin n) : ∃ x, π x=t := ⟨rep t,sec t⟩
  have repr (x : Fin A.order) : R x (rep (π x)) := (eq ..).mp (sec _).symm
  let add (u v : Fin n) := π (A.add (rep u) (rep v))
  let neg (u : Fin n) := π (A.neg (rep u))
  have plus (u v : Fin A.order) : π (A.add u v)=add (π u) (π v) := by
    apply (eq ..).mpr
    obtain ⟨x,hx⟩ := repr u
    obtain ⟨y,hy⟩ := repr v
    refine ⟨X x y,?_⟩
    rw [K.mix,← hx,← hy]
    ac_rfl
  have minus (u : Fin A.order) : π (A.neg u)=neg (π u) := by
    apply (eq ..).mpr
    obtain ⟨x,hx⟩ := repr u
    exact ⟨x,by rw [← hx,A.neg_add,selfNeg]⟩
  let B : FinAbelianGroup := {
    order := n
    order_pos := (π A.zero).pos
    zero := π A.zero
    add := add
    neg := neg
    add_assoc := by
      intro u v w
      obtain ⟨a,rfl⟩ := onto u
      obtain ⟨b,rfl⟩ := onto v
      obtain ⟨c,rfl⟩ := onto w
      simp only [← plus,A.add_assoc]
    add_comm := by
      intro u v
      obtain ⟨a,rfl⟩ := onto u
      obtain ⟨b,rfl⟩ := onto v
      rw [← plus,← plus,A.add_comm]
    zero_add := by
      intro u
      obtain ⟨a,rfl⟩ := onto u
      rw [← plus,A.zero_add]
    add_left_neg := by
      intro u
      obtain ⟨a,rfl⟩ := onto u
      rw [← minus,← plus,A.add_left_neg] }
  exact ⟨⟨B,π,rep,sec,rfl,plus,minus,eq⟩⟩

namespace Fibre

variable {A : FinAbelianGroup} {K : Plane A} (Q : Fibre A K)

def lift (f : Fin Q.B.order) (x : Fin 4) := A.add (Q.rep f) (K.e x)

theorem projLift (f : Fin Q.B.order) (x : Fin 4) : Q.π (Q.lift f x)=f :=
  ((Q.same _ _).mpr ⟨x,rfl⟩).symm.trans (Q.section_eq f)

theorem liftAdd (f : Fin Q.B.order) (x y : Fin 4) :
    Q.lift f (X x y)=A.add (Q.lift f x) (K.e y) := by
  simp only [lift,K.mix,A.add_assoc]

theorem liftExists (f : Fin Q.B.order) (u : Fin A.order) (h : Q.π u=f) :
    ∃ x, Q.lift f x=u := (Q.same _ _).mp ((Q.section_eq f).trans h.symm)

theorem drop (x : Fin 4) : Q.π (K.e x)=Q.B.zero := by
  rw [← Q.zero]
  apply Eq.symm
  exact (Q.same _ _).mpr ⟨x,A.zero_add _⟩

theorem liftBij : IsBijective (rect Q.lift) := by
  constructor
  · intro u v h
    obtain ⟨⟨f,x⟩,rfl⟩ := packBij.2 u
    obtain ⟨⟨g,y⟩,rfl⟩ := packBij.2 v
    simp only [rectPack] at h
    have e := congrArg Q.π h
    simp only [Q.projLift] at e
    subst g
    have ex := K.inj (A.add_left_cancel h)
    rw [ex]
  · intro u
    obtain ⟨x,hx⟩ := Q.liftExists (Q.π u) u rfl
    exact ⟨tbPack (Q.π u) x,by simpa only [rectPack] using hx⟩

theorem sixteen (c : Fin A.order) (S : SixRegCayley A) (f : Fin 4 → Fin Q.B.order)
    (h : ∀ u, ComplementMember A S c u → ∃ i, f i=Q.π u) :
    ∃ xs : Fin 16 → Fin A.order, ∀ u, ComplementMember A S c u → ∃ t, xs t=u := by
  refine ⟨rect (fun i x => Q.lift (f i) x),?_⟩
  intro u hu
  obtain ⟨i,hi⟩ := h u hu
  obtain ⟨x,hx⟩ := Q.liftExists (f i) u hi.symm
  exact ⟨tbPack i x,by simpa only [rectPack] using hx⟩

end Fibre

def SmallExit (A : FinAbelianGroup) (S : SixRegCayley A) : Prop :=
  ∃ c, (∃ r, S.gens r=c) ∧ A.add c c≠A.zero ∧
    ∃ xs : Fin 16 → Fin A.order,
      ∀ v, ComplementMember A S c v → ∃ t : Fin 16, xs t=v

theorem little {A : FinAbelianGroup} {K : Plane A} {S : SixRegCayley A} (Q : Fibre A K)
    (c u : Fin A.order) (hc : ∃ r, S.gens r=c) (hcc : A.add c c≠A.zero)
    (gen : ∀ r, S.gens r≠c → S.gens r≠A.neg c →
      Q.π (S.gens r)=Q.B.zero ∨ Q.π (S.gens r)=Q.π u ∨ Q.π (S.gens r)=Q.B.neg (Q.π u))
    (h : Q.B.add (Q.π u) (Q.π u)=Q.B.zero) : SmallExit A S := by
  let a := Q.π u
  have hn : Q.B.neg a=a := Q.B.add_left_cancel ((Q.B.add_right_neg a).trans h.symm)
  have closed (v : Fin A.order) (hv : ComplementMember A S c v) :
      Q.π v=Q.B.zero ∨ Q.π v=a := by
    induction hv with
    | zero => exact Or.inl Q.zero
    | step r _ ne nn ih =>
      rw [Q.plus]
      rcases gen r ne nn with he | he | he <;> rw [he] <;>
        rcases ih with hh | hh <;> rw [hh] <;>
        simp_all only [Q.B.add_zero,Q.B.zero_add,a,true_or,or_true]
  refine ⟨c,hc,hcc,Q.sixteen c S (fun i => if i=0 then Q.B.zero else a) ?_⟩
  intro v hv
  rcases closed v hv with h | h
  · exact ⟨0,by simpa using h.symm⟩
  · exact ⟨1,by simpa using h.symm⟩

theorem mappedReach {A : FinAbelianGroup} {K : Plane A} {S : SixRegCayley A}
    (Q : Fibre A K) (g : Directions A S) (hi : Q.π g.i=Q.B.zero)
    (hj : Q.π g.j=Q.B.zero) (x y : Fin Q.B.order) :
    CayleyReach Q.B (twoPairSteps Q.B (Q.π g.a) (Q.π g.b)) x y := by
  have go {u v : Fin A.order} (r : CayleyReach A S.gens u v) :
      CayleyReach Q.B (twoPairSteps Q.B (Q.π g.a) (Q.π g.b)) (Q.π u) (Q.π v) := by
    induction r with
    | refl => exact .refl _
    | step _ ha ih =>
      obtain ⟨i,rfl⟩ := ha
      rw [Q.plus]
      rcases g.mem i with e | e | e | e | e | e
      · rw [e,hi,Q.B.add_zero]
        exact ih
      · rw [e,hj,Q.B.add_zero]
        exact ih
      · exact .step ih ⟨0,by rw [e]; rfl⟩
      · exact .step ih ⟨1,by rw [e,Q.minus]; rfl⟩
      · exact .step ih ⟨2,by rw [e]; rfl⟩
      · exact .step ih ⟨3,by rw [e,Q.minus]; rfl⟩
  simpa only [Q.section_eq] using go (S.connected (Q.rep x) (Q.rep y))

def dir {α : Type} (a b : α) (i : Fin 2) := if i=0 then a else b

theorem pairEnds (B : FinAbelianGroup) (a b : Fin B.order) (ha : a≠B.zero) (hb : b≠B.zero)
    (i : Fin 2) (v : Fin B.order) :
    (twoPairEdgeGraph B a b ha hb).ends (block (i,v))=(v,B.add v (dir a b i)) := by
  have ht := v.isLt
  have h (s : Fin 2) :
      (⟨(block (s,v)).val%B.order,Nat.mod_lt _ B.order_pos⟩ : Fin B.order)=v := by
    apply Fin.ext
    change (v.val+B.order*s.val)%B.order=v.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
  rcases two i with rfl | rfl
  · simp only [twoPairEdgeGraph, tbPairEnds]
    rw [h 0]
    simp only [block, dir, show v.val + B.order * (0 : Fin 2).val < B.order by omega, ↓reduceIte]
  · simp only [twoPairEdgeGraph, tbPairEnds]
    rw [h 1]
    simp only [block, dir, show ¬ ((1 : Fin 2) = 0) by decide,
               show ¬ (v.val + B.order * (1 : Fin 2).val < B.order) by omega, ↓reduceIte]

def multiple (B : FinAbelianGroup) (a : Fin B.order) : Nat → Fin B.order
  | 0 => B.zero
  | t+1 => B.add (multiple B a t) a

theorem multipleAdd (B : FinAbelianGroup) (a : Fin B.order) (s t : Nat) :
    multiple B a (s+t)=B.add (multiple B a s) (multiple B a t) := by
  induction t with
  | zero => simp [multiple,B.add_zero]
  | succ t ih => rw [Nat.add_succ, multiple, multiple, ih, B.add_assoc]

theorem least {P : Nat → Prop} {t : Nat} (h : P t) :
    ∃ m, P m ∧ ∀ j, j<m → ¬ P j := by
  classical
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : ∃ j, j<t ∧ P j
    · obtain ⟨j,hj,hp⟩ := e
      exact ih j hj hp
    · exact ⟨t,h,fun j hj hp => e ⟨j,hj,hp⟩⟩

theorem orbit (B : FinAbelianGroup) (a : Fin B.order) :
    ∃ (m : Nat) (hm : 0<m) (v : Fin m → Fin B.order), Function.Injective v ∧
      v (firstV hm)=B.zero ∧ ∀ t, v (cycNext hm t)=B.add (v t) a := by
  let w := multiple B a
  have ret (i j : Nat) (lt : i<j) (eq : w i=w j) : w (j-i)=B.zero := by
    apply B.add_left_cancel (x := w i)
    rw [← multipleAdd,show i+(j-i)=j by omega,B.add_zero]
    exact eq.symm
  have dh : ∃ i j : Fin (B.order+1), i≠j ∧ w i.val=w j.val := by
    classical
    by_cases e : ∃ i j : Fin (B.order+1), i≠j ∧ w i.val=w j.val
    · exact e
    · have bi : Function.Injective (fun i : Fin (B.order+1) => w i.val) := by
        intro u v he
        by_cases huv : u=v
        · exact huv
        · exact False.elim (e ⟨u,v,huv,he⟩)
      have hh := bound _ bi
      omega
  obtain ⟨u,t,ne,eq⟩ := dh
  have ex : ∃ m, 0<m ∧ w m=B.zero := by
    by_cases h : u.val<t.val
    · exact ⟨_,by omega,ret _ _ h eq⟩
    · have g : t.val<u.val := by
        have z : u.val≠t.val := fun e => ne (Fin.ext e)
        omega
      exact ⟨_,by omega,ret _ _ g eq.symm⟩
  obtain ⟨m,hm⟩ := ex
  obtain ⟨m,⟨hp,hz⟩,hmin⟩ := least (P:=fun s => 0<s ∧ w s=B.zero) hm
  refine ⟨m,hp,fun i => w i.val,?_,rfl,?_⟩
  · intro x y hxy
    apply Fin.ext
    by_cases h : x.val<y.val
    · exact False.elim (hmin _ (by omega) ⟨by omega,ret _ _ h hxy⟩)
    by_cases g : y.val<x.val
    · exact False.elim (hmin _ (by omega) ⟨by omega,ret _ _ g hxy.symm⟩)
    omega
  · intro t
    change w (cycNext hp t).val=w (t.val+1)
    rw [nextVal]
    split
    · rfl
    · have e : t.val+1=m := by omega
      rw [e,hz]
      rfl

theorem doubled (B : FinAbelianGroup) (a b : Fin B.order)
    (ha : a≠B.zero) (hb : b≠B.zero) (hn : 5≤B.order) (parallel : b=a ∨ b=B.neg a)
    (conn : ∀ x y, CayleyReach B (twoPairSteps B a b) x y) :
    HasEdgeIdTwoDecomp (twoPairEdgeGraph B a b ha hb) := by
  obtain ⟨m,hm,v,vi,v0,vs⟩ := orbit B a
  let P (x : Fin B.order) := ∃ t, v t=x
  have plus {x} (p : P x) : P (B.add x a) := by
    obtain ⟨t,rfl⟩ := p
    exact ⟨_,vs t⟩
  have minus {x} (p : P x) : P (B.add x (B.neg a)) := by
    obtain ⟨t,rfl⟩ := p
    obtain ⟨s,hs⟩ := (nextBij hm).2 t
    have e := vs s
    rw [hs] at e
    exact ⟨s,by rw [e,undo]⟩
  have go {x y} (h : CayleyReach B (twoPairSteps B a b) x y) : P x → P y := by
    induction h with
    | refl => exact id
    | step _ he ih =>
      obtain ⟨i,rfl⟩ := he
      intro px
      have py := ih px
      rcases four i with rfl | rfl | rfl | rfl
      · exact plus py
      · exact minus py
      · change P (B.add _ b)
        rcases parallel with h | h <;> rw [h]
        · exact plus py
        · exact minus py
      · change P (B.add _ (B.neg b))
        rcases parallel with h | h
        · rw [h]
          exact minus py
        · rw [h,B.neg_neg]
          exact plus py
  have vb : IsBijective v := ⟨fun _ _ e => vi e,fun y => go (conn B.zero y) ⟨_,v0⟩⟩
  have eq := tbFinSize v vb
  subst m
  let tail (c : Fin 2) (t : Fin B.order) :=
    if c=0 ∨ b=a then v t else v (cycNext hm t)
  have bt (c : Fin 2) : IsBijective (tail c) := by
    by_cases h : c=0 ∨ b=a
    · simpa only [tail,ite_eq_left h] using vb
    · simpa only [tail,ite_eq_right h] using IsBijective.comp vb (nextBij hm)
  let es (c : Fin 2) (t : Fin B.order) := block (c,tail c t)
  refine ⟨{ n_ge_three := by omega
            verts := fun _ => v
            edges := es
            is_ham := ?_
            edge_disjoint := ?_
            edge_cover := ?_ }⟩
  · intro c
    refine ⟨by omega,vb,?_,?_⟩
    · intro i j h
      exact (bt c).1 _ _ (congrArg Prod.snd (blockBij.1 _ _ h))
    · intro t
      apply (usame (p := (v t, v (cycNext hm t))) (q := (twoPairEdgeGraph B a b ha hb).ends (block (c, tail c t)))).mp
      rw [pairEnds]
      by_cases hc : c=0
      · exact Or.inl (by simp [tail,dir,hc,vs])
      by_cases he : b=a
      · exact Or.inl (by simp [tail,dir,hc,he,vs])
      have he' := parallel.resolve_left he
      have hna : B.neg a ≠ a := fun h => he (he'.trans h)
      apply Or.inr
      simp [tail,dir,hc,Prod.swap,vs,he',hna,undo]
  · intro i j eq
    have h : (0 : Fin 2)=1 := congrArg Prod.fst (blockBij.1 _ _ eq)
    contradiction
  · intro e
    obtain ⟨⟨c,t⟩,rfl⟩ := blockBij.2 e
    obtain ⟨i,hi⟩ := (bt c).2 t
    exact ⟨c,i,by simp [es,hi]⟩

theorem fromCover {n : Nat} {A : FinAbelianGroup} (S : SixRegCayley A)
    (G : EdgeIdGraph n (3*n)) (f : Fin n → Fin A.order) (hf : IsBijective f)
    (cover : ∀ t i, ∃ e, U (f t,A.add (f t) (S.gens i)) (mpair f (G.ends e)))
    (hd : HasEdgeIdThreeDecomp G) : HasThreeHamiltonDecomp A S := by
  classical
  let nb (z : Fin 6 × Fin n) := (f z.2,A.add (f z.2) (S.gens z.1))
  let dart (d : Fin 2 × Fin (3*n)) :=
    if d.1=0 then mpair f (G.ends d.2) else (mpair f (G.ends d.2)).swap
  have ni : Function.Injective nb := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    obtain rfl := hf.1 u v (congrArg Prod.fst h)
    exact Prod.ext (S.gens_inj (A.add_left_cancel (congrArg Prod.snd h))) rfl
  have has (z : Fin 6 × Fin n) : ∃ d, dart d=nb z := by
    obtain ⟨e,h | h⟩ := cover z.2 z.1
    · exact ⟨(0,e),h.symm⟩
    · exact ⟨(1,e),h.symm⟩
  let pick z := Classical.choose (has z)
  have pickEq z : dart (pick z)=nb z := Classical.choose_spec (has z)
  have pi : Function.Injective pick := by
    intro x y e
    apply ni
    rw [← pickEq,← pickEq,e]
  have onto := gridOnto (by omega : 6*n=2*(3*n)) pick pi
  have di : Function.Injective dart := by
    intro d e h
    obtain ⟨z,rfl⟩ := onto d
    obtain ⟨w,rfl⟩ := onto e
    rw [pickEq,pickEq] at h
    exact congrArg pick (ni h)
  have adjEdge (e : Fin (3*n)) :
      CayleyAdj A S.gens (f (G.ends e).1) (f (G.ends e).2) := by
    obtain ⟨⟨i,t⟩,he⟩ := onto (0,e)
    have h := pickEq (i,t)
    rw [he] at h
    have h₁ : f (G.ends e).1=f t := congrArg Prod.fst h
    have h₂ : f (G.ends e).2=A.add (f t) (S.gens i) := congrArg Prod.snd h
    exact ⟨i,by rw [h₁,h₂]⟩
  let adj (u v : Fin n) := CayleyAdj A S.gens (f u) (f v)
  have simple (e e' : Fin (3*n)) (h : SameUndirEdge (G.ends e).1 (G.ends e).2
      (G.ends e').1 (G.ends e').2) : e=e' := by
    rcases umap f (usame.mpr h) with he | he
    · exact congrArg Prod.snd (di (show dart (0,e)=dart (0,e') from he))
    · exact congrArg Prod.snd (di (show dart (0,e)=dart (1,e') from he))
  have matchAdj (u v : Fin n) : adj u v ↔
      ∃ e : Fin (3*n), SameUndirEdge u v (G.ends e).1 (G.ends e).2 := by
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨e,he⟩ := cover u i
      rw [hi] at he
      refine ⟨e,?_⟩
      rcases usame.mp he with ⟨h,g⟩ | ⟨h,g⟩
      · exact Or.inl ⟨hf.1 _ _ h,hf.1 _ _ g⟩
      · exact Or.inr ⟨hf.1 _ _ h,hf.1 _ _ g⟩
    · rintro ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact adjEdge e
      · exact S.adj_symm (adjEdge e)
  exact HasSimpleThreeDecomp.transport f hf (fun _ _ => Iff.rfl)
    (HasEdgeIdThreeDecomp.toSimple G simple matchAdj (fun _ _ h => S.adj_symm h) hd)

def along {n : Nat} (c : Fin 2) (t : Fin n) (x : Fin 4) : Slot n :=
  (if c=0 then 1 else 2,t,x)

theorem liftBase {A : FinAbelianGroup} {S : SixRegCayley A} {K : Plane A}
    (Q : Fibre A K) (g : Directions A S) (hi : K.e 1=g.i) (hj : K.e 2=g.j)
    (hn : 5≤Q.B.order) (ha : Q.π g.a≠Q.B.zero) (hb : Q.π g.b≠Q.B.zero)
    (w : EdgeIdTwoDecomp (twoPairEdgeGraph Q.B (Q.π g.a) (Q.π g.b) ha hb))
    (hfgraph : FGraphAllProp) : HasThreeHamiltonDecomp A S := by
  let P := w.verts
  let s := dir g.a g.b
  let baseId (c : Fin 2) (t : Fin Q.B.order) :=
    unb (a:=2) (b:=Q.B.order) (w.edges c t)
  have step (c : Fin 2) (t : Fin Q.B.order) :
      U (P c t,P c (cycNext t.pos t))
        ((baseId c t).2,Q.B.add (baseId c t).2 (Q.π (s (baseId c t).1))) := by
    have h := (usame (p := (P c t, P c (cycNext t.pos t))) (q := (twoPairEdgeGraph Q.B (Q.π g.a) (Q.π g.b) ha hb).ends (w.edges c t))).mpr ((w.is_ham c).step_ends t)
    have eq : block (baseId c t)=w.edges c t := block_unb _
    rw [← eq,pairEnds] at h
    have ds (i : Fin 2) : dir (Q.π g.a) (Q.π g.b) i=Q.π (s i) := by
      rcases two i with rfl | rfl <;> rfl
    simpa only [ds] using h
  have positive (f : Fin Q.B.order) (a : Fin A.order) :
      ∃ d : Fin 4, ∀ x, Q.lift (Q.B.add f (Q.π a)) (X x d)=A.add (Q.lift f x) a := by
    obtain ⟨d,hd⟩ := Q.liftExists (Q.B.add f (Q.π a)) (A.add (Q.lift f 0) a)
      (by rw [Q.plus,Q.projLift])
    refine ⟨d,fun x => ?_⟩
    rw [xcomm x d,Q.liftAdd,hd]
    have he : A.add (Q.lift f 0) (K.e x)=Q.lift f x := by rw [← Q.liftAdd,zerox]
    rw [← he]
    ac_rfl
  have matching (c : Fin 2) (t : Fin Q.B.order) :
      ∃ d : Fin 4, ∀ y : Fin 4, ∃ x : Fin 4,
        U (Q.lift (baseId c t).2 y,A.add (Q.lift (baseId c t).2 y) (s (baseId c t).1))
          (Q.lift (P c t) x,Q.lift (P c (cycNext t.pos t)) (X x d)) := by
    obtain ⟨d,hd⟩ := positive (baseId c t).2 (s (baseId c t).1)
    refine ⟨d,?_⟩
    rcases usame.mp (step c t) with ⟨e,f⟩ | ⟨e,f⟩
    · dsimp only at e f
      exact fun y => ⟨y, Or.inl (Prod.ext (by rw [e]) (by rw [f, ← hd]))⟩
    · dsimp only at e f
      exact fun y => ⟨X y d, Or.inr (Prod.ext (by simp only [Prod.swap, f, xundo]) (by simp only [Prod.swap, e, ← hd]))⟩
  let sh c t := Classical.choose (matching c t)
  let b : Bundle Q.B.order := ⟨hn,P 0,P 1,(w.is_ham 0).verts_bij,(w.is_ham 1).verts_bij,
    sh 0,sh 1⟩
  let f := rect Q.lift
  let hit (u v : Fin A.order) := ∃ e, U (u,v) (mpair f (b.graph.ends e))
  have crossEnd (c : Fin 2) (t : Fin Q.B.order) (x : Fin 4) :
      mpair f (b.graph.ends (code (along c t x))) =
        (Q.lift (P c t) x,Q.lift (P c (cycNext t.pos t)) (X x (sh c t))) := by
    rw [b.real]
    rcases two c with rfl | rfl <;> simp [along,b,Bundle.ends,mpair,f]
  have posHit (u : Fin A.order) (i : Fin 2) : hit u (A.add u (s i)) := by
    let v := Q.π u
    obtain ⟨y,hy⟩ := Q.liftExists v u rfl
    obtain ⟨c,t,he⟩ := w.edge_cover (block (i,v))
    have eq : baseId c t=(i,v) := by simp [baseId,he]
    have hh := Classical.choose_spec (matching c t) y
    change ∃ x, U (Q.lift (baseId c t).2 y,A.add (Q.lift (baseId c t).2 y) (s (baseId c t).1))
      (Q.lift (P c t) x,Q.lift (P c (cycNext t.pos t)) (X x (sh c t))) at hh
    rw [eq] at hh
    obtain ⟨x,hx⟩ := hh
    exact ⟨code (along c t x),by rw [crossEnd,← hy]; exact hx⟩
  have negHit (u : Fin A.order) (i : Fin 2) : hit u (A.add u (A.neg (s i))) := by
    obtain ⟨e,he⟩ := posHit (A.add u (A.neg (s i))) i
    rw [undo'] at he
    exact ⟨e,urev he⟩
  have localHit (u : Fin A.order) (i : Fin 4) (h : i=1 ∨ i=2) : hit u (A.add u (K.e i)) := by
    let v := Q.π u
    obtain ⟨x,hx⟩ := Q.liftExists v u rfl
    have he : ∃ r, U (x,X x i) (tbSquare r) := by
      rcases h with rfl | rfl
      · obtain ⟨r,_,h⟩ := squareI x 0
        exact ⟨r,by simpa only [xzero] using h⟩
      · obtain ⟨r,_,h⟩ := squareJ x 0
        exact ⟨r,by simpa only [xzero] using h⟩
    obtain ⟨r,hr⟩ := he
    refine ⟨code (0,v,r),?_⟩
    rw [b.real,← hx,← Q.liftAdd]
    simpa [Bundle.ends,mpair,f,tbLocal] using umap (Q.lift v) hr
  apply fromCover S b.graph f Q.liftBij
  · intro t r
    change hit (f t) (A.add (f t) (S.gens r))
    rcases g.mem r with e | e | e | e | e | e <;> rw [e]
    · rw [← hi]
      exact localHit _ 1 (Or.inl rfl)
    · rw [← hj]
      exact localHit _ 2 (Or.inr rfl)
    · exact posHit _ 0
    · exact negHit _ 0
    · exact posHit _ 1
    · exact negHit _ 1
  · exact lemma_twisted_c4_bundle_from hfgraph Q.B.order hn b.C b.D b.hC b.hD b.g b.h

end
end TwoInv

theorem theorem_two_involutions_from (hfgraph : FGraphAllProp)
    (hBFM : BFM89Hypothesis) (hSmall : SmallQuarticFibreHypothesis)
    (A : FinAbelianGroup) (S : SixRegCayley A)
    (hinv : ∃ (i₁ i₂ : Fin 6), i₁ ≠ i₂ ∧ A.IsInvolution (S.gens i₁) ∧
      A.IsInvolution (S.gens i₂) ∧
      ∀ j : Fin 6, j ≠ i₁ → j ≠ i₂ → ¬ A.IsInvolution (S.gens j)) :
    HasThreeHamiltonDecomp A S := by
  classical
  obtain ⟨i,j,hij,hi,hj,rest⟩ := hinv
  obtain ⟨g⟩ := getDirs A S i j hij hi hj rest
  by_cases small : SmallExit A S
  · obtain ⟨c,hc,hcc,xs⟩ := small
    exact hSmall A S c hc hcc xs
  obtain ⟨K,ei,ej⟩ := planeFor g
  obtain ⟨Q⟩ := quotient A K
  have qi : Q.π g.i=Q.B.zero := ei ▸ Q.drop 1
  have qj : Q.π g.j=Q.B.zero := ej ▸ Q.drop 2
  have hn : 5≤Q.B.order := by
    by_cases h : 5≤Q.B.order
    · exact h
    · apply False.elim
      apply small
      refine ⟨g.a,g.namedA,g.ha,Q.sixteen g.a S (fun t => ix Q.B.order_pos t.val) ?_⟩
      intro u _
      have e := (Q.π u).isLt
      exact ⟨⟨(Q.π u).val,by omega⟩,Fin.ext (Nat.mod_eq_of_lt e)⟩
  have aa : Q.B.add (Q.π g.a) (Q.π g.a)≠Q.B.zero := by
    intro h
    apply small
    apply little Q g.b g.a g.namedB g.hb _ h
    intro r ne nn
    rcases g.mem r with e | e | e | e | e | e <;> grind only [Q.minus]
  have bb : Q.B.add (Q.π g.b) (Q.π g.b)≠Q.B.zero := by
    intro h
    apply small
    apply little Q g.a g.b g.namedA g.ha _ h
    intro r ne nn
    rcases g.mem r with e | e | e | e | e | e <;> grind only [Q.minus]
  have ha : Q.π g.a≠Q.B.zero := fun e => aa (by rw [e,Q.B.zero_add])
  have hb : Q.π g.b≠Q.B.zero := fun e => bb (by rw [e,Q.B.zero_add])
  have conn := mappedReach Q g qi qj
  have base : HasEdgeIdTwoDecomp (twoPairEdgeGraph Q.B (Q.π g.a) (Q.π g.b) ha hb) := by
    by_cases e : Q.π g.a=Q.π g.b
    · exact doubled _ _ _ ha hb hn (Or.inl e.symm) conn
    by_cases f : Q.π g.a=Q.B.neg (Q.π g.b)
    · have eq := congrArg Q.B.neg f
      rw [Q.B.neg_neg] at eq
      exact doubled _ _ _ ha hb hn (Or.inr eq.symm) conn
    · exact hBFM Q.B _ _ ha hb aa bb e f conn
  obtain ⟨w⟩ := base
  exact liftBase Q g ei ej hn ha hb w hfgraph

/-- Lemma 6 (Twisted `C_4`-bundle): unconditional for all `N ≥ 5`. -/
theorem lemma_twisted_c4_bundle (N : Nat) (hN : 5 ≤ N)
    (C D : Fin N → Fin N) (hC : IsBijective C) (hD : IsBijective D)
    (gC gD : Fin N → Fin 4) :
    HasEdgeIdThreeDecomp (twistedBundleGraph N hN C D gC gD) :=
  lemma_twisted_c4_bundle_from fgraph_all N hN C D hC hD gC gD

/-- Theorem A (`k = 2` involutions): full unconditional reduction to BFM89 and small quartic fibres. -/
theorem theorem_two_involutions
    (hBFM : BFM89Hypothesis) (hSmall : SmallQuarticFibreHypothesis)
    (A : FinAbelianGroup) (S : SixRegCayley A)
    (hinv : ∃ (i₁ i₂ : Fin 6), i₁ ≠ i₂ ∧ A.IsInvolution (S.gens i₁) ∧
      A.IsInvolution (S.gens i₂) ∧
      ∀ j : Fin 6, j ≠ i₁ → j ≠ i₂ → ¬ A.IsInvolution (S.gens j)) :
    HasThreeHamiltonDecomp A S :=
  theorem_two_involutions_from fgraph_all hBFM hSmall A S hinv

end AlspachSixReg
