import AlspachSixReg.SpecGate
import AlspachSixReg.Reflection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

/- AlspachSixReg/MirrorExtension.lean
   Mirror extension lemma (`lem:mirror`) and kernel-reducible transverse-layer verifier.
   Horizontal edges are unordered. A true direction reads a run from the
   closing matching to the straight matching, including a one-vertex run. -/

namespace AlspachSixReg
namespace Mirror

abbrev Pos (w : Nat) := Nat × Fin w

def pos {m w : Nat} (hw : 0 < w) (u : Fin (m * w)) : Pos w :=
  (u.val / w, ⟨u.val % w, Nat.mod_lt _ hw⟩)

def pack {m w : Nat} (i : Nat) (hi : i < m) (x : Fin w) : Fin (m * w) :=
  ⟨w * i + x.val, by
    have h := Nat.mul_le_mul_left w (show i + 1 ≤ m by omega)
    rw [Nat.mul_succ, Nat.mul_comm w m] at h
    have := x.isLt
    omega⟩

@[simp] theorem pos_pack {m w : Nat} (hw : 0 < w) (i : Nat) (hi : i < m) (x : Fin w) :
    pos hw (pack i hi x) = (i, x) := by
  apply Prod.ext
  · simp [pos, pack, Nat.mul_add_div hw, Nat.div_eq_of_lt x.isLt]
  · apply Fin.ext
    simp [pos, pack, Nat.mod_eq_of_lt x.isLt]

theorem pos_inj {m w : Nat} (hw : 0 < w) : Function.Injective (@pos m w hw) := by
  intro u v h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun p : Pos w => p.2.val) h
  change u.val / w = v.val / w at h₁
  change u.val % w = v.val % w at h₂
  apply Fin.ext
  calc
    u.val = w * (u.val / w) + u.val % w := (Nat.div_add_mod _ _).symm
    _ = w * (v.val / w) + v.val % w := by rw [h₁, h₂]
    _ = v.val := Nat.div_add_mod _ _

abbrev Horizontal {w : Nat} (B : Fin w → Fin w → Prop) (x y : Fin w) :=
  B x y ∨ B y x

abbrev Straight {w : Nat} (a b : Pos w) := a.1 + 1 = b.1 ∧ a.2 = b.2

abbrev Wrap {w : Nat} (m : Nat) (t : Fin w → Fin w) (a b : Pos w) :=
  a.1 + 1 = m ∧ b.1 = 0 ∧ t a.2 = b.2

abbrev Adj {w : Nat} (m : Nat) (B : Fin w → Fin w → Prop) (t : Fin w → Fin w)
    (a b : Pos w) :=
  (a.1 = b.1 ∧ Horizontal B a.2 b.2) ∨ Straight a b ∨ Straight b a ∨
    Wrap m t a b ∨ Wrap m t b a

abbrev Along {w : Nat} (m : Nat) (t : Fin w → Fin w) (d : Fin w → Bool)
    (a b : Pos w) : Prop :=
  if a.1 = 0 then
    if b.1 = 0 then d a.2 = d b.2
    else if d a.2 then Straight a b else Wrap m t b a
  else if b.1 = 0 then
    if d b.2 then Wrap m t a b else Straight b a
  else True

end Mirror

def layeredAdj (m w : Nat) (hw : 0 < w) (B : Fin w → Fin w → Prop)
    (t : Fin w → Fin w) (u v : Fin (m * w)) : Prop :=
  Mirror.Adj m B t (Mirror.pos hw u) (Mirror.pos hw v)

structure TransverseLayerWitness (m w : Nat) (hm : 2 ≤ m) (hw : 0 < w)
    (B : Fin w → Fin w → Prop) (t : Fin w → Fin w) where
  t_bij : IsBijective t
  t_no_fix_two : m = 2 → ∀ x, t x ≠ x
  decomp : SimpleThreeDecomp (m * w) (layeredAdj m w hw B t)
  dir : Fin 3 → Fin w → Bool
  transverse : ∀ c i, Mirror.Along m t (dir c)
    (Mirror.pos hw (decomp.cyc c i))
    (Mirror.pos hw (decomp.cyc c (cycNext (by have := decomp.n_ge_three; omega) i)))

abbrev TransverseLayerDecomp (m w : Nat) (hm : 2 ≤ m) (hw : 0 < w)
    (B : Fin w → Fin w → Prop) (t : Fin w → Fin w) : Prop :=
  Nonempty (TransverseLayerWitness m w hm hw B t)

namespace TransverseLayerDecomp

variable {m w : Nat} {hm : 2 ≤ m} {hw : 0 < w}
  {B : Fin w → Fin w → Prop} {t : Fin w → Fin w}

noncomputable def witness (h : TransverseLayerDecomp m w hm hw B t) :
    TransverseLayerWitness m w hm hw B t := Classical.choice h

theorem t_bij (h : TransverseLayerDecomp m w hm hw B t) : IsBijective t :=
  (witness h).t_bij

theorem t_no_fix_two (h : TransverseLayerDecomp m w hm hw B t) :
    m = 2 → ∀ x, t x ≠ x := (witness h).t_no_fix_two

noncomputable def decomp (h : TransverseLayerDecomp m w hm hw B t) :=
  (witness h).decomp

noncomputable def dir (h : TransverseLayerDecomp m w hm hw B t) := (witness h).dir

theorem transverse (h : TransverseLayerDecomp m w hm hw B t) (c : Fin 3) (i : Fin (m*w)) :
    Mirror.Along m t (dir h c) (Mirror.pos hw ((decomp h).cyc c i))
      (Mirror.pos hw ((decomp h).cyc c (cycNext (by have := (decomp h).n_ge_three; omega) i))) :=
  (witness h).transverse c i

end TransverseLayerDecomp

namespace Mirror

structure Iso (A C : Type) where
  f : A → C
  g : C → A
  gf : ∀ a, g (f a) = a
  fg : ∀ c, f (g c) = c

theorem Iso.bij {A C : Type} (e : Iso A C) : IsBijective e.f :=
  ⟨fun a b h => (e.gf a).symm.trans ((congrArg e.g h).trans (e.gf b)),
   fun b => ⟨e.g b, e.fg b⟩⟩

noncomputable def isoOf {A C : Type} (f : A → C) (h : IsBijective f) : Iso A C where
  f := f
  g b := Classical.choose (h.2 b)
  gf a := h.1 _ _ (Classical.choose_spec (h.2 (f a)))
  fg b := Classical.choose_spec (h.2 b)

def Iso.rev {A C : Type} (e : Iso A C) : Iso C A := ⟨e.g, e.f, e.fg, e.gf⟩

def Iso.thenIso {A C D : Type} (e : Iso A C) (j : Iso C D) : Iso A D :=
  ⟨fun a => j.f (e.f a), fun d => e.g (j.g d),
   fun a => by rw [j.gf, e.gf], fun d => by rw [e.fg, j.fg]⟩

def walk {A : Type} (f : A → A) (a : A) : Nat → A
  | 0 => a
  | k + 1 => f (walk f a k)

theorem walk_add {A : Type} (f : A → A) (a : A) (i j : Nat) :
    walk f a (i + j) = walk f (walk f a i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg f ih

def Path {A : Type} (f : A → A) (a b : A) := ∃ k, walk f a k = b

theorem stay {A : Type} {f : A → A} (a : A) : Path f a a := ⟨0, rfl⟩

theorem hop {A : Type} {f : A → A} {a b : A} (h : f a = b) : Path f a b := ⟨1, h⟩

theorem join {A : Type} {f : A → A} {a b c : A} :
    Path f a b → Path f b c → Path f a c := by
  rintro ⟨i, rfl⟩ ⟨j, rfl⟩
  exact ⟨i+j, walk_add f a i j⟩

theorem alongPath {A : Type} {f : A → A} {P : A → Prop} {a b : A}
    (step : ∀ z, P z → P (f z)) (h : Path f a b) : P a → P b := by
  obtain ⟨k, rfl⟩ := h
  intro ha
  induction k with
  | zero => exact ha
  | succ k ih => exact step _ ih

theorem backPath {A : Type} {f : A → A} {P : A → Prop} {a b : A}
    (step : ∀ z, P (f z) → P z) (h : Path f a b) : P b → P a := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => exact id
  | succ k ih => exact fun h => ih (step _ h)

theorem finPath {n : Nat} (hn : 0 < n) (i j : Fin n) : Path (cycNext hn) i j := by
  have hv (k : Nat) : (walk (cycNext hn) i k).val = (i.val + k) % n := by
    induction k with
    | zero => simp [walk, Nat.mod_eq_of_lt i.isLt]
    | succ k ih =>
      change ((walk (cycNext hn) i k).val + 1) % n = _
      simp only [ih, Nat.mod_add_mod, Nat.add_assoc]
  refine ⟨n - i.val + j.val, Fin.ext ?_⟩
  rw [hv, show i.val + (n - i.val + j.val) = n + j.val by have := i.isLt; omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]

def previous {n : Nat} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n-1 else i.val-1, by split <;> have := i.isLt <;> omega⟩

theorem next_val {n : Nat} (hn : 0 < n) (i : Fin n) :
    (cycNext hn i).val = if i.val+1 < n then i.val+1 else 0 := by
  change (i.val+1) % n = _
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · have : i.val+1 = n := by have := i.isLt; omega
    rw [this, Nat.mod_self]

theorem prev_next {n : Nat} (hn : 0 < n) (i : Fin n) : previous hn (cycNext hn i) = i := by
  apply Fin.ext
  simp only [previous, next_val]
  have := i.isLt
  by_cases h : i.val + 1 < n <;> simp [h] <;> omega

theorem next_prev {n : Nat} (hn : 0 < n) (i : Fin n) : cycNext hn (previous hn i) = i := by
  apply Fin.ext
  rw [next_val]
  simp only [previous]
  have := i.isLt
  by_cases h : i.val = 0 <;> simp [h] <;> (try split) <;> omega

theorem least {P : Nat → Prop} (ex : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  classical
  obtain ⟨k, hk⟩ := ex
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j, j < k ∧ P j
    · obtain ⟨j, hj, hp⟩ := h
      exact ih j hj hp
    · exact ⟨k, hk, fun j hj => by
        apply Decidable.by_contra
        intro hn
        exact h ⟨j, by omega, hj⟩⟩

private theorem listND {A : Type} {n : Nat} (e : Fin n → A) (h : Function.Injective e) :
    (List.ofFn e).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj he
  simp only [List.getElem_ofFn] at he
  exact congrArg Fin.val (h he)

private theorem sizeEq {n m : Nat} (e : Iso (Fin n) (Fin m)) : n = m := by
  have a := listND e.f (fun {_ _} h => e.bij.1 _ _ h)
  have b := listND (fun i : Fin m => i) (fun {_ _} h => h)
  have h := (List.perm_ext_iff_of_nodup a b).mpr (by
    intro y
    simp only [List.mem_ofFn]
    exact ⟨fun _ => ⟨y, rfl⟩, fun _ => e.bij.2 y⟩)
  simpa only [List.length_ofFn] using h.length_eq

theorem enumerate {A : Type} {n : Nat} (hn : 0 < n) (card : Iso A (Fin n))
    (f : A → A) (z : A) (all : ∀ a, Path f z a) (pre : ∃ a, f a = z) :
    ∃ e : Iso (Fin n) A, ∀ i, f (e.f i) = e.f (cycNext hn i) := by
  obtain ⟨a, ha⟩ := pre
  obtain ⟨j, hj⟩ := all a
  have ret : ∃ p, 0 < p ∧ walk f z p = z :=
    ⟨j+1, by omega, (congrArg f hj).trans ha⟩
  obtain ⟨p, ⟨hp, loop⟩, minP⟩ := least ret
  let v (i : Fin p) := walk f z i.val
  have sep (i j : Fin p) (lt : i.val < j.val) (eq : v i = v j) : False := by
    let k := p-j.val
    have hjp := j.isLt
    have h₁ : j.val+k = p := by dsimp [k]; omega
    have h₂ : walk f z (i.val+k) = z := by
      rw [walk_add, show walk f z i.val = walk f z j.val from eq, ← walk_add, h₁, loop]
    have := minP (i.val+k) ⟨by dsimp [k]; omega, h₂⟩
    dsimp [k] at this
    omega
  have bij : IsBijective v := by
    constructor
    · intro i j he
      apply Fin.ext
      by_cases hl : i.val < j.val
      · exact False.elim (sep i j hl he)
      · by_cases hr : j.val < i.val
        · exact False.elim (sep j i hr he.symm)
        · omega
    · intro b
      obtain ⟨k, hk, mk⟩ := least (all b)
      have hlt : k < p := by
        apply Decidable.by_contra
        intro h
        have hsum : p+(k-p) = k := by omega
        have he : walk f z (k-p) = b := by
          have hh := walk_add f z p (k-p)
          rw [hsum, loop] at hh
          exact hh.symm.trans hk
        have := mk (k-p) he
        omega
      exact ⟨⟨k, hlt⟩, hk⟩
  let e := isoOf v bij
  have hpn := sizeEq (e.thenIso card)
  subst p
  refine ⟨e, fun i => ?_⟩
  change walk f z (i.val+1) = walk f z (cycNext hn i).val
  rw [next_val]
  split
  · rfl
  · have hlast : i.val+1=n := by have := i.isLt; omega
    simpa only [hlast] using (show walk f z n = walk f z 0 from loop)

abbrev Old (X Y : Type) := Sum X Y

inductive New (X Y : Type) where
  | lo (x : X)
  | mid (x : X)
  | hi (x : X)
  | away (y : Y)

section Split

variable {X Y : Type}

def base : New X Y → Old X Y
  | .lo x | .mid x | .hi x => .inl x
  | .away y => .inr y

/-- The directed old edge supplying the colour of a new edge. -/
def project (L R : X → Y) : New X Y → New X Y → Old X Y × Old X Y
  | .mid x, .mid y => (.inl y, .inl x)
  | .lo x, .mid _ => (.inl x, .inr (R x))
  | .mid _, .lo x => (.inr (R x), .inl x)
  | .hi x, .mid _ => (.inl x, .inr (L x))
  | .mid _, .hi x => (.inr (L x), .inl x)
  | a, b => (base a, base b)

def shape (L R : X → Y) : New X Y → New X Y → Prop
  | .lo _, .lo _ | .mid _, .mid _ | .hi _, .hi _ | .away _, .away _ => True
  | .lo x, .mid y | .mid x, .lo y | .hi x, .mid y | .mid x, .hi y => x = y
  | .away y, .lo x | .lo x, .away y => y = L x
  | .away y, .hi x | .hi x, .away y => y = R x
  | _, _ => False

theorem project_swap (L R : X → Y) (u v : New X Y) :
    project L R v u = (project L R u v).swap := by cases u <;> cases v <;> rfl

theorem shape_swap (L R : X → Y) (u v : New X Y) :
    shape L R v u ↔ shape L R u v := by cases u <;> cases v <;> simp [shape, eq_comm]

def rule (L R : X → Y) (d : X → Bool) : Old X Y → Old X Y → Prop
  | .inl x, .inl z => d x = d z
  | .inl x, .inr y => y = if d x then R x else L x
  | .inr y, .inl x => y = if d x then L x else R x
  | .inr _, .inr _ => True

def ports (L R : X → Y) : Old X Y → Old X Y → Prop
  | .inl x, .inr y | .inr y, .inl x => y = L x ∨ y = R x
  | _, _ => True

theorem rule_ports {L R : X → Y} {d : X → Bool} {a b : Old X Y}
    (h : rule L R d a b) : ports L R a b := by
  cases a with
  | inl x => cases b <;> cases hd : d x <;> simp_all [ports, rule]
  | inr y =>
    cases b with
    | inr z => exact True.intro
    | inl x => cases hd : d x <;> simp_all [ports, rule]

def advance [DecidableEq Y] (L R : X → Y) (f g : Old X Y → Old X Y) :
    New X Y → New X Y
  | .lo x => match f (.inl x) with
    | .inl z => .lo z
    | .inr y => if y = L x then .away y else .mid x
  | .hi x => match f (.inl x) with
    | .inl z => .hi z
    | .inr y => if y = R x then .away y else .mid x
  | .mid x => match g (.inl x) with
    | .inl z => .mid z
    | .inr y => if y = L x then .hi x else .lo x
  | .away y => match f (.inr y) with
    | .inl x => if y = L x then .lo x else .hi x
    | .inr z => .away z

theorem advance_iff [DecidableEq Y] (L R : X → Y) (ne : ∀ x, L x ≠ R x)
    (f g : Old X Y → Old X Y) (gf : ∀ a, g (f a) = a) (fg : ∀ a, f (g a) = a)
    (ok : ∀ a, ports L R a (f a)) (u v : New X Y) :
    advance L R f g u = v ↔
      shape L R u v ∧ f (project L R u v).1 = (project L R u v).2 := by
  cases u with
  | lo x =>
    have h := ok (.inl x)
    cases he : f (.inl x) <;> cases v <;>
      simp_all [advance, project, base, shape, ports] <;> grind
  | hi x =>
    have h := ok (.inl x)
    cases he : f (.inl x) <;> cases v <;>
      simp_all [advance, project, base, shape, ports] <;> grind
  | mid x =>
    have h := ok (g (.inl x))
    rw [fg] at h
    have rev (a b : Old X Y) : f a = b ↔ g b = a :=
      ⟨fun e => e ▸ gf a, fun e => e ▸ fg b⟩
    cases he : g (.inl x) <;> cases v <;>
      simp_all [advance, project, base, shape, ports] <;> grind
  | away y =>
    have h := ok (.inr y)
    cases he : f (.inr y) <;> cases v <;>
      simp_all [advance, project, base, shape, ports] <;> grind

def front (d : X → Bool) : Old X Y → New X Y
  | .inl x => if d x then .lo x else .hi x
  | .inr y => .away y

def rear (d : X → Bool) : Old X Y → New X Y
  | .inl x => if d x then .hi x else .lo x
  | .inr y => .away y

def legs (d : X → Bool) (s : New X Y → New X Y) : Old X Y → Old X Y → Prop
  | .inl x, .inl z =>
    s (front d (.inl x)) = front d (.inl z) ∧ s (.mid z) = .mid x ∧
    s (rear d (.inl x)) = rear d (.inl z)
  | .inl x, .inr y => s (front d (.inl x)) = .mid x ∧ s (rear d (.inl x)) = .away y
  | .inr y, .inl z => s (.away y) = front d (.inl z) ∧ s (.mid z) = rear d (.inl z)
  | .inr y, .inr z => s (.away y) = .away z

theorem three_legs [DecidableEq Y] (L R : X → Y) (ne : ∀ x, L x ≠ R x)
    (d : X → Bool) (f g : Old X Y → Old X Y) (gf : ∀ a, g (f a) = a)
    (ok : ∀ a, rule L R d a (f a)) (a : Old X Y) :
    legs d (advance L R f g) a (f a) := by
  have h := ok a
  have back := gf a
  generalize he : f a = b at h back ⊢
  cases a with
  | inl x =>
    cases b with
    | inl z => cases hx : d x <;> cases hz : d z <;>
        simp_all [legs, advance, front, rear, rule]
    | inr y => cases hx : d x <;>
        simp_all [legs, advance, front, rear, rule] <;> grind
  | inr y =>
    cases b with
    | inl x => cases hx : d x <;>
        simp_all [legs, advance, front, rear, rule] <;> grind
    | inr z => simp_all [legs, advance]

/-- The end of a run connects its first copy to its middle copy.
    Its beginning connects the middle copy to the last copy. -/
theorem visit (d : X → Bool) (s : New X Y → New X Y) (f : Old X Y → Old X Y)
    (steps : ∀ a, legs d s a (f a)) (all : ∀ a b, Path f a b) (y : Y)
    (onto : ∀ a, ∃ b, f b = a) :
    (∀ v, Path s (.away y) v) ∧ ∃ v, s v = .away y := by
  let P : Old X Y → Prop := fun
    | .inl x => Path s (front d (.inl x)) (.mid x)
    | .inr _ => True
  let Q : Old X Y → Prop := fun
    | .inl x => Path s (.mid x) (rear d (.inl x))
    | .inr _ => True
  have pstep (a) : P (f a) → P a := by
    have h := steps a
    generalize f a = b at h ⊢
    cases a with
    | inr _ => exact fun _ => True.intro
    | inl x =>
      cases b with
      | inr _ => exact fun _ => hop h.1
      | inl z => exact fun hz => join (hop h.1) (join hz (hop h.2.1))
  have qstep (a) : Q a → Q (f a) := by
    have h := steps a
    generalize f a = b at h ⊢
    cases b with
    | inr _ => exact fun _ => True.intro
    | inl z =>
      cases a with
      | inr _ => exact fun _ => hop h.2
      | inl x => exact fun hx => join (hop h.2.1) (join hx (hop h.2.2))
  have p (a) : P a := backPath pstep (all a (.inr y)) True.intro
  have q (a) : Q a := alongPath qstep (all (.inr y) a) True.intro
  have fstep (a) : Path s (front d a) (front d (f a)) := by
    have h := steps a
    generalize f a = b at h ⊢
    cases a with
    | inr _ =>
      cases b with
      | inr _ => exact hop h
      | inl _ => exact hop h.1
    | inl x =>
      cases b with
      | inl _ => exact hop h.1
      | inr _ => exact join (p (.inl x)) (join (q (.inl x)) (hop h.2))
  have frontAll (a) : Path s (.away y) (front d a) :=
    alongPath (P := fun b => Path s (.away y) (front d b))
      (fun b hb => join hb (fstep b)) (all (.inr y) a) (stay _)
  have middle (x) := join (frontAll (.inl x)) (p (.inl x))
  have last (x) := join (middle x) (q (.inl x))
  constructor
  · intro v
    cases v with
    | away z => exact frontAll (.inr z)
    | mid x => exact middle x
    | lo x =>
      cases h : d x with
      | true => simpa [front, h] using frontAll (.inl x)
      | false => simpa [rear, h] using last x
    | hi x =>
      cases h : d x with
      | false => simpa [front, h] using frontAll (.inl x)
      | true => simpa [rear, h] using last x
  · obtain ⟨a, ha⟩ := onto (.inr y)
    have h := steps a
    rw [ha] at h
    cases a with
    | inr z => exact ⟨.away z, h⟩
    | inl x => exact ⟨rear d (.inl x), h.2⟩

end Split

abbrev Far (m w : Nat) := Fin (m-1) × Fin w

def oldPos {m w : Nat} : Old (Fin w) (Far m w) → Pos w
  | .inl x => (0,x)
  | .inr y => (y.1.val+1,y.2)

def newPos {m w : Nat} : New (Fin w) (Far m w) → Pos w
  | .lo x => (0,x)
  | .mid x => (1,x)
  | .hi x => (2,x)
  | .away y => (y.1.val+3,y.2)

theorem pairEq {A C : Type} {p q : A × C} :
    p = q ↔ p.1 = q.1 ∧ p.2 = q.2 :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩

structure Layout (A : Type) (m w : Nat) where
  xy : A → Pos w
  bound : ∀ a, (xy a).1 < m
  inj : Function.Injective xy
  onto : ∀ i, i < m → ∀ x, ∃ a, xy a = (i,x)

noncomputable def Layout.chart {A : Type} {m w : Nat} (D : Layout A m w)
    (hw : 0 < w) : Iso A (Fin (m*w)) := by
  let e (a : A) := pack (D.xy a).1 (D.bound a) (D.xy a).2
  have h (a) : pos hw (e a) = D.xy a := pos_pack hw _ _ _
  apply isoOf e
  constructor
  · intro a b eq
    exact D.inj ((h a).symm.trans ((congrArg (pos hw) eq).trans (h b)))
  · intro u
    obtain ⟨a, ha⟩ := D.onto (pos hw u).1 ((Nat.div_lt_iff_lt_mul hw).mpr u.isLt) (pos hw u).2
    exact ⟨a, pos_inj hw ((h a).trans ha)⟩

theorem Layout.coords {A : Type} {m w : Nat} (D : Layout A m w) (hw : 0 < w) (a : A) :
    pos hw ((D.chart hw).f a) = D.xy a := pos_pack hw (D.xy a).1 (D.bound a) (D.xy a).2

def oldLayout {m w : Nat} (hm : 2 ≤ m) : Layout (Old (Fin w) (Far m w)) m w where
  xy := oldPos
  bound a := by
    cases a with
    | inl x => change 0 < m; omega
    | inr y => change y.1.val+1 < m; have := y.1.isLt; omega
  inj := by
    intro a b h
    cases a <;> cases b <;> simp_all [oldPos, pairEq, Fin.ext_iff] <;> grind
  onto i hi x := by
    cases i with
    | zero => exact ⟨.inl x,rfl⟩
    | succ j => exact ⟨.inr (⟨j,by omega⟩,x),rfl⟩

def newLayout {m w : Nat} (hm : 2 ≤ m) : Layout (New (Fin w) (Far m w)) (m+2) w where
  xy := newPos
  bound a := by
    cases a with
    | lo x => change 0 < m+2; omega
    | mid x => change 1 < m+2; omega
    | hi x => change 2 < m+2; omega
    | away y => change y.1.val+3 < m+2; have := y.1.isLt; omega
  inj := by
    intro a b h
    cases a <;> cases b <;> simp_all [newPos, pairEq, Fin.ext_iff] <;> grind
  onto i hi x := by
    match i with
    | 0 => exact ⟨.lo x,rfl⟩
    | 1 => exact ⟨.mid x,rfl⟩
    | 2 => exact ⟨.hi x,rfl⟩
    | j+3 => exact ⟨.away (⟨j,by omega⟩,x),rfl⟩

def leftEnd {m w : Nat} (hm : 2 ≤ m) (e : Iso (Fin w) (Fin w)) (x : Fin w) : Far m w :=
  (⟨m-2,by omega⟩,e.g x)

def rightEnd {m w : Nat} (hm : 2 ≤ m) (x : Fin w) : Far m w := (⟨0,by omega⟩,x)

theorem atLeft {m w : Nat} (hm : 2 ≤ m) (e : Iso (Fin w) (Fin w)) (y : Far m w) (x : Fin w) :
    y = leftEnd hm e x ↔ y.1.val+2 = m ∧ e.f y.2 = x := by
  constructor
  · rintro rfl
    exact ⟨by change m-2+2=m; omega, e.fg x⟩
  · rintro ⟨h,k⟩
    exact Prod.ext (Fin.ext (by change y.1.val=m-2; omega))
      ((e.gf y.2).symm.trans (congrArg e.g k))

theorem atRight {m w : Nat} (hm : 2 ≤ m) (y : Far m w) (x : Fin w) :
    y = rightEnd hm x ↔ y.1.val=0 ∧ y.2=x := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨h,k⟩; exact Prod.ext (Fin.ext h) k

theorem endsNe {m w : Nat} (hm : 2 ≤ m) (e : Iso (Fin w) (Fin w))
    (hn : m=2 → ∀ x, e.f x ≠ x) (x : Fin w) : leftEnd hm e x ≠ rightEnd hm x := by
  intro eq
  have h := (atLeft hm e (rightEnd hm x) x).mp eq.symm
  exact hn h.1.symm x h.2

theorem leftRow {m w : Nat} (hm : 2 ≤ m) (e : Iso (Fin w) (Fin w)) (x : Fin w) :
    (leftEnd hm e x).1.val = m-2 := rfl

theorem leftLabel {m w : Nat} (hm : 2 ≤ m) (e : Iso (Fin w) (Fin w)) (x : Fin w) :
    (leftEnd hm e x).2 = e.g x := rfl

theorem rightRow {m w : Nat} (hm : 2 ≤ m) (x : Fin w) :
    (rightEnd hm x).1.val = 0 := rfl

theorem rightLabel {m w : Nat} (hm : 2 ≤ m) (x : Fin w) :
    (rightEnd hm x).2 = x := rfl

theorem geometry {m w : Nat} (hm : 2 ≤ m) (B : Fin w → Fin w → Prop)
    (e : Iso (Fin w) (Fin w)) (u v : New (Fin w) (Far m w)) :
    Adj (m+2) B e.f (newPos u) (newPos v) ↔
      shape (leftEnd hm e) (rightEnd hm) u v ∧
      Adj m B e.f (oldPos (project (leftEnd hm e) (rightEnd hm) u v).1)
        (oldPos (project (leftEnd hm e) (rightEnd hm) u v).2) := by
  have hlast : m-2+1+1=m := by omega
  cases u <;> cases v <;>
    simp only [shape, project, base, newPos, oldPos, Adj, Horizontal, Straight, Wrap,
      atLeft, atRight, leftRow, leftLabel, rightRow, rightLabel, e.fg] <;> grind (splits := 24)

theorem oldRule {m w : Nat} (hm : 2 ≤ m) (e : Iso (Fin w) (Fin w))
    (d : Fin w → Bool) (a b : Old (Fin w) (Far m w)) :
    Along m e.f d (oldPos a) (oldPos b) ↔ rule (leftEnd hm e) (rightEnd hm) d a b := by
  cases a with
  | inl x => cases b <;> cases hx : d x <;>
      simp [Along, oldPos, rule, hx, Straight, Wrap, atLeft, atRight] <;> grind
  | inr y =>
    cases b with
    | inr z => simp [Along, oldPos, rule]
    | inl x => cases hx : d x <;>
        simp [Along, oldPos, rule, hx, Straight, Wrap, atLeft, atRight] <;> grind

def rule3 {X Y : Type} (d : X → Bool) : New X Y → New X Y → Prop
  | .lo x, .lo z => d x=d z
  | .lo x, .mid _ | .away _, .lo x => d x=true
  | .mid _, .lo x | .lo x, .away _ => d x=false
  | _,_ => True

theorem rule3_project {X Y : Type} (L R : X → Y) (ne : ∀ x, L x ≠ R x)
    (d : X → Bool) (u v : New X Y) (hs : shape L R u v)
    (hr : rule L R d (project L R u v).1 (project L R u v).2) : rule3 d u v := by
  cases u <;> cases v <;> simp_all [rule3, shape, rule, project, base] <;> grind

theorem newRule {m w : Nat} (hm : 2 ≤ m) (e : Iso (Fin w) (Fin w))
    (d : Fin w → Bool) (u v : New (Fin w) (Far m w))
    (hs : shape (leftEnd hm e) (rightEnd hm) u v) (hr : rule3 d u v) :
    Along (m+2) e.f d (newPos u) (newPos v) := by
  cases u <;> cases v <;>
    simp_all [Along, newPos, Straight, Wrap, rule3, shape, atLeft, atRight] <;> grind

abbrev Inc {A : Type} (f : A → A) (a b : A) := f a = b ∨ f b = a

structure System (A : Type) (n : Nat) (hn : 0 < n)
    (G : A → A → Prop) (T : Fin 3 → A → A → Prop) where
  f : Fin 3 → A → A
  order : Fin 3 → Iso (Fin n) A
  follows : ∀ c i, f c ((order c).f i) = (order c).f (cycNext hn i)
  legal : ∀ c a, G a (f c a)
  unique : ∀ c d a b, Inc (f c) a b → Inc (f d) a b → c=d
  cover : ∀ a b, G a b → ∃ c, Inc (f c) a b
  direct : ∀ c a, T c a (f c a)

theorem occurs {A : Type} {n : Nat} (hn : 0 < n)
    (K : Iso A (Fin n)) (e : Iso (Fin n) A) (z : Fin n → Fin n)
    (rep : ∀ i, K.f (e.f i) = z i) (f : A → A)
    (step : ∀ i, f (e.f i) = e.f (cycNext hn i)) (a b : A) :
    (∃ i, SameUndirEdge (K.f a) (K.f b) (z i) (z (cycNext hn i))) ↔ Inc f a b := by
  have inj {x y} (h : K.f x = K.f y) := K.bij.1 x y h
  constructor
  · rintro ⟨i, ⟨ha,hb⟩ | ⟨ha,hb⟩⟩
    · simp only [← rep, ← step] at ha hb
      exact Or.inl ((congrArg f (inj ha)).trans (inj hb).symm)
    · simp only [← rep, ← step] at ha hb
      exact Or.inr ((congrArg f (inj hb)).trans (inj ha).symm)
  · rintro (h | h)
    · exact ⟨e.g a, Or.inl (by constructor <;> simp only [← rep, ← step, e.fg, h])⟩
    · exact ⟨e.g b, Or.inr (by constructor <;> simp only [← rep, ← step, e.fg, h])⟩

private theorem common {n : Nat} {u v a b x y : Fin n} :
    SameUndirEdge u v a b → SameUndirEdge u v x y → SameUndirEdge a b x y := by
  unfold SameUndirEdge
  grind

noncomputable def readSystem {A : Type} {m w : Nat} {hm : 2 ≤ m} {hw : 0 < w}
    {B : Fin w → Fin w → Prop} {t : Fin w → Fin w}
    (D : TransverseLayerWitness m w hm hw B t) (M : Layout A m w) (hn : 0 < m*w) :
    System A (m*w) hn (fun a b => Adj m B t (M.xy a) (M.xy b))
      (fun c a b => Along m t (D.dir c) (M.xy a) (M.xy b)) := by
  let K := M.chart hw
  let E (c : Fin 3) := (isoOf (D.decomp.cyc c) (D.decomp.is_ham c).bijective).thenIso K.rev
  let f (c : Fin 3) (a : A) := (E c).f (cycNext hn ((E c).g a))
  have rep (c i) : K.f ((E c).f i) = D.decomp.cyc c i := K.fg _
  have step (c i) : f c ((E c).f i) = (E c).f (cycNext hn i) := by
    dsimp only [f]
    rw [(E c).gf]
  have coord (c i) : pos hw (D.decomp.cyc c i) = M.xy ((E c).f i) :=
    (congrArg (pos hw) (rep c i).symm).trans (M.coords hw _)
  have used (c) := occurs hn K (E c) (D.decomp.cyc c) (rep c) (f c) (step c)
  refine ⟨f,E,step,?_,?_,?_,?_⟩
  · intro c a
    obtain ⟨i,rfl⟩ := (E c).bij.2 a
    have h := (D.decomp.is_ham c).step_adj i
    change Adj m B t (pos hw (D.decomp.cyc c i))
      (pos hw (D.decomp.cyc c (cycNext hn i))) at h
    simpa only [coord, step] using h
  · intro c d a b hc hd
    obtain ⟨i,hi⟩ := (used c a b).mpr hc
    obtain ⟨j,hj⟩ := (used d a b).mpr hd
    apply Decidable.by_contra
    intro he
    exact D.decomp.edge_disjoint c d he i j (common hi hj)
  · intro a b h
    have H : layeredAdj m w hw B t (K.f a) (K.f b) := by
      simpa only [layeredAdj, K, M.coords] using h
    obtain ⟨c,i,he⟩ := D.decomp.edge_cover _ _ H
    exact ⟨c,(used c a b).mp ⟨i,he⟩⟩
  · intro c a
    obtain ⟨i,rfl⟩ := (E c).bij.2 a
    simpa only [coord, step] using D.transverse c i

noncomputable def writeSystem {A : Type} {m w : Nat} {hm : 2 ≤ m} {hw : 0 < w}
    {B : Fin w → Fin w → Prop} {t : Fin w → Fin w}
    (bij : IsBijective t) (nf : m=2 → ∀ x, t x ≠ x) (n3 : 3 ≤ m*w)
    (d : Fin 3 → Fin w → Bool) (M : Layout A m w)
    (S : System A (m*w) (by omega) (fun a b => Adj m B t (M.xy a) (M.xy b))
      (fun c a b => Along m t (d c) (M.xy a) (M.xy b))) :
    TransverseLayerWitness m w hm hw B t := by
  let hn : 0 < m*w := by omega
  let K := M.chart hw
  let z c i := K.f ((S.order c).f i)
  have used (c) := occurs hn K (S.order c) (z c) (fun _ => rfl) (S.f c) (S.follows c)
  have point (c i) : pos hw (z c i) = M.xy ((S.order c).f i) := M.coords hw _
  refine { t_bij := bij, t_no_fix_two := nf, dir := d, decomp := ?_, transverse := ?_ }
  · refine { n_ge_three := n3, cyc := z, is_ham := ?_, edge_disjoint := ?_, edge_cover := ?_ }
    · intro c
      refine ⟨n3, IsBijective.comp K.bij (S.order c).bij, fun i => ?_⟩
      simpa only [layeredAdj, point, S.follows] using S.legal c ((S.order c).f i)
    · intro c b ne i j he
      let a := (S.order c).f i
      let v := S.f c a
      have hit : Inc (S.f b) a v := (used b a v).mp ⟨j, by
        simpa only [v,a,S.follows,z] using he⟩
      exact ne (S.unique c b a v (Or.inl rfl) hit)
    · intro u v h
      obtain ⟨a,rfl⟩ := K.bij.2 u
      obtain ⟨b,rfl⟩ := K.bij.2 v
      have hh : Adj m B t (M.xy a) (M.xy b) := by
        simpa only [layeredAdj,K,M.coords] using h
      obtain ⟨c,hc⟩ := S.cover a b hh
      obtain ⟨i,hi⟩ := (used c a b).mpr hc
      exact ⟨c,i,hi⟩
  · intro c i
    change Along m t (d c) (pos hw (z c i)) (pos hw (z c (cycNext hn i)))
    simpa only [point,S.follows] using S.direct c ((S.order c).f i)

theorem mapPath {A C : Type} {f : A → A} {s : C → C} (q : A → C)
    (comm : ∀ a, q (f a) = s (q a)) {a b : A} (h : Path f a b) : Path s (q a) (q b) := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨k,?_⟩
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg s ih).trans (comm _).symm

noncomputable def extend {m w : Nat} {hm : 2 ≤ m} {hw : 0 < w}
    {B : Fin w → Fin w → Prop} {t : Fin w → Fin w}
    (D : TransverseLayerWitness m w hm hw B t) :
    TransverseLayerWitness (m+2) w (by omega) hw B t := by
  classical
  let O := Old (Fin w) (Far m w)
  let V := New (Fin w) (Far m w)
  let K := isoOf t D.t_bij
  let L := leftEnd hm K
  let R := @rightEnd m w hm
  have ne : ∀ x, L x ≠ R x := endsNe hm K D.t_no_fix_two
  let n := m*w
  have hn : 0 < n := by have := D.decomp.n_ge_three; dsimp [n]; omega
  have n3 : 3 ≤ (m+2)*w := Nat.le_trans D.decomp.n_ge_three
    (Nat.mul_le_mul_right w (show m ≤ m+2 by omega))
  let S := readSystem D (oldLayout hm) hn
  let f := S.f
  let g (c : Fin 3) (a : O) := (S.order c).f (previous hn ((S.order c).g a))
  have gf (c a) : g c (f c a) = a := by
    obtain ⟨i,rfl⟩ := (S.order c).bij.2 a
    simp only [f,S.follows,g,(S.order c).gf,prev_next]
  have fg (c a) : f c (g c a) = a := by
    simp only [f,g,S.follows,next_prev,(S.order c).fg]
  have conn (c : Fin 3) (a b : O) : Path (f c) a b := by
    obtain ⟨i,rfl⟩ := (S.order c).bij.2 a
    obtain ⟨j,rfl⟩ := (S.order c).bij.2 b
    exact mapPath (S.order c).f (fun q => (S.follows c q).symm) (finPath hn i j)
  have orient (c a) : rule L R (D.dir c) a (f c a) :=
    (oldRule hm K (D.dir c) a _).mp (S.direct c a)
  let s (c : Fin 3) := advance L R (f c) (g c)
  have arc (c : Fin 3) (u v : V) :
      s c u = v ↔ shape L R u v ∧ f c (project L R u v).1 = (project L R u v).2 :=
    advance_iff L R ne _ _ (gf c) (fg c) (fun a => rule_ports (orient c a)) u v
  have inc (c : Fin 3) (u v : V) :
      Inc (s c) u v ↔ shape L R u v ∧ Inc (f c) (project L R u v).1 (project L R u v).2 := by
    unfold Inc
    rw [arc c u v,arc c v u,project_swap L R u v,shape_swap L R u v]
    simp only [Prod.swap]
    grind
  let N := (newLayout (w := w) hm).chart hw
  have enum (c : Fin 3) : ∃ E : Iso (Fin ((m+2)*w)) V,
      ∀ i, s c (E.f i) = E.f (cycNext (by omega) i) := by
    let y : Far m w := R ⟨0,hw⟩
    have h := visit (D.dir c) (s c) (f c) (three_legs L R ne _ _ _ (gf c) (orient c))
      (conn c) y (fun a => ⟨g c a,fg c a⟩)
    exact enumerate (by omega) N (s c) (.away y) h.1 h.2
  apply writeSystem D.t_bij (by intro eq; omega) n3 D.dir (newLayout hm)
  refine { f := s, order := fun c => Classical.choose (enum c),
           follows := fun c => Classical.choose_spec (enum c),
           legal := ?_, unique := ?_, cover := ?_, direct := ?_ }
  · intro c u
    have h := (arc c u (s c u)).mp rfl
    apply (geometry hm B K u (s c u)).mpr
    exact ⟨h.1,h.2 ▸ S.legal c (project L R u (s c u)).1⟩
  · intro c b u v hc hb
    exact S.unique c b _ _ ((inc c u v).mp hc).2 ((inc b u v).mp hb).2
  · intro u v huv
    have h := (geometry hm B K u v).mp huv
    obtain ⟨c,hc⟩ := S.cover _ _ h.2
    exact ⟨c,(inc c u v).mpr ⟨h.1,hc⟩⟩
  · intro c u
    have h := (arc c u (s c u)).mp rfl
    apply newRule hm K (D.dir c) u (s c u) h.1
    apply rule3_project L R ne _ _ _ h.1
    exact h.2 ▸ orient c (project L R u (s c u)).1

end Mirror

theorem mirror_extend_two {m w : Nat} {hm : 2 ≤ m} {hw : 0 < w}
    {B : Fin w → Fin w → Prop} {t : Fin w → Fin w} :
    TransverseLayerDecomp m w hm hw B t →
      TransverseLayerDecomp (m+2) w (by omega) hw B t :=
  fun ⟨D⟩ => ⟨Mirror.extend D⟩

theorem mirror_extend_all {m w : Nat} {hm : 2 ≤ m} {hw : 0 < w}
    {B : Fin w → Fin w → Prop} {t : Fin w → Fin w}
    (D : TransverseLayerDecomp m w hm hw B t) (k : Nat) :
    HasSimpleThreeDecomp ((m+2*k)*w) (layeredAdj (m+2*k) w hw B t) := by
  have h (j : Nat) : TransverseLayerDecomp (m+2*j) w (by omega) hw B t := by
    induction j with
    | zero => simpa using D
    | succ j ih => simpa only [Nat.mul_succ,Nat.add_assoc] using mirror_extend_two ih
  obtain ⟨W⟩ := h k
  exact ⟨W.decomp⟩

structure LayerEdgeTables (m w : Nat) where
  horizontal : Vector (Vector (Fin w) 4) w
  twist : Vector (Fin w) w
  inverseTwist : Vector (Fin w) w
  ends : Vector (Fin (m*w) × Fin (m*w)) (3*(m*w))

abbrev LayerEdgeTables.fibre {m w : Nat} (E : LayerEdgeTables m w) (x y : Fin w) :=
  ∃ j : Fin 4, (E.horizontal.get x).get j = y

namespace Mirror

def flatLayout {m w : Nat} (hw : 0 < w) : Layout (Fin (m*w)) m w where
  xy := pos hw
  inj := pos_inj hw
  bound u := (Nat.div_lt_iff_lt_mul hw).mpr u.isLt
  onto i hi x := ⟨pack i hi x,pos_pack hw i hi x⟩

def across {m w : Nat} (hw : 0 < w) (E : LayerEdgeTables m w)
    (u : Fin (m*w)) (j : Fin 4) : Fin (m*w) :=
  pack (pos hw u).1 ((Nat.div_lt_iff_lt_mul hw).mpr u.isLt)
    ((E.horizontal.get (pos hw u).2).get j)

def above {m w : Nat} (hm : 2 ≤ m) (hw : 0 < w) (E : LayerEdgeTables m w)
    (u : Fin (m*w)) : Fin (m*w) :=
  if h : (pos hw u).1+1 < m then pack ((pos hw u).1+1) h (pos hw u).2
  else pack 0 (by omega) (E.twist.get (pos hw u).2)

theorem generators {m w : Nat} (hm : 2 ≤ m) (hw : 0 < w) (E : LayerEdgeTables m w)
    (P : Fin (m*w) → Fin (m*w) → Prop) (sym : ∀ a b, P a b → P b a)
    (h : ∀ a j, P a (across hw E a j)) (v : ∀ a, P a (above hm hw E a)) :
    ∀ a b, layeredAdj m w hw E.fibre E.twist.get a b → P a b := by
  have hor (a b : Fin (m*w)) (eq : (pos hw a).1 = (pos hw b).1)
      (hb : E.fibre (pos hw a).2 (pos hw b).2) : P a b := by
    obtain ⟨j,hj⟩ := hb
    have he : across hw E a j = b := pos_inj hw (by
      unfold across
      rw [pos_pack hw (pos hw a).1 ((Nat.div_lt_iff_lt_mul hw).mpr a.isLt)]
      exact Prod.ext eq hj)
    exact he ▸ h a j
  have vert (a b : Fin (m*w))
      (hb : Straight (pos hw a) (pos hw b) ∨ Wrap m E.twist.get (pos hw a) (pos hw b)) :
      P a b := by
    have bl : (pos hw b).1 < m := (Nat.div_lt_iff_lt_mul hw).mpr b.isLt
    have he : above hm hw E a = b := by
      apply pos_inj hw
      unfold above
      split <;> rw [pos_pack] <;> apply Prod.ext <;>
        rcases hb with ⟨hl,hx⟩ | ⟨hl,hz,hx⟩ <;> dsimp only <;> first | assumption | omega
    exact he ▸ v a
  intro a b hab
  rcases hab with ⟨eq,hb | hb⟩ | hs | hs | ht | ht
  · exact hor a b eq hb
  · exact sym b a (hor b a eq.symm hb)
  · exact vert a b (Or.inl hs)
  · exact sym b a (vert b a (Or.inl hs))
  · exact vert a b (Or.inr ht)
  · exact sym b a (vert b a (Or.inr ht))

structure Three (A : Type) where
  a : A
  b : A
  c : A

def Three.atColour {A : Type} (s : Three A) (c : Fin 3) : A :=
  match c.val with | 0 => s.a | 1 => s.b | _ => s.c

structure Tables where
  word : Three (Array Nat)
  index : Three (Array Nat)
  edge : Three (Array Nat)
  owner : Array (Nat × Nat)
  direction : Three (Array Bool)

def table {A : Type} (n : Nat) (xs : List A) : Array A := ⟨xs.take (n+1)⟩

def tables (n w : Nat) (C : SexticCert) (a b c : List Bool) : Tables :=
  ⟨⟨table n C.v0,table n C.v1,table n C.v2⟩,
   ⟨table n C.v0Inv,table n C.v1Inv,table n C.v2Inv⟩,
   ⟨table n C.e0,table n C.e1,table n C.e2⟩,table (3*n) C.owner,
   ⟨table w a,table w b,table w c⟩⟩

def bounded {n : Nat} (hn : 0 < n) (x : Nat) : Fin n := ⟨x % n,Nat.mod_lt _ hn⟩

def entry (a : Three (Array Nat)) (c : Fin 3) (i : Nat) := (a.atColour c).getD i 0

def word {n : Nat} (hn : 0 < n) (C : Tables) (c : Fin 3) (i : Fin n) :=
  bounded hn (entry C.word c i.val)

def index {n : Nat} (hn : 0 < n) (C : Tables) (c : Fin 3) (i : Fin n) :=
  bounded hn (entry C.index c i.val)

def direction {w : Nat} (C : Tables) (c : Fin 3) (x : Fin w) :=
  (C.direction.atColour c).getD x.val false

def successor {n : Nat} (hn : 0 < n) (C : Tables) (c : Fin 3) (u : Fin n) :=
  word hn C c (cycNext hn (index hn C c u))

abbrev Lengths (n w : Nat) (C : Tables) :=
  C.owner.size = 3*n ∧ ∀ c, (C.word.atColour c).size=n ∧ (C.index.atColour c).size=n ∧
    (C.edge.atColour c).size=n ∧ (C.direction.atColour c).size=w

abbrev TwistOK {m w : Nat} (E : LayerEdgeTables m w) (x : Fin w) :=
  E.inverseTwist.get (E.twist.get x)=x ∧ E.twist.get (E.inverseTwist.get x)=x ∧
  (m=2 → E.twist.get x ≠ x)

abbrev RowOK {m w : Nat} (hw : 0 < w) (hn : 0 < m*w)
    (E : LayerEdgeTables m w) (C : Tables) (c : Fin 3) (i : Fin (m*w)) : Prop :=
  let u := word hn C c i
  let v := word hn C c (cycNext hn i)
  let e := entry C.edge c i.val
  let ends := E.ends.get (bounded (show 0 < 3*(m*w) by omega) e)
  (index hn C c u=i ∧ word hn C c (index hn C c i)=i) ∧
  (Adj m E.fibre E.twist.get (pos hw u) (pos hw v) ∧
   Along m E.twist.get (direction C c) (pos hw u) (pos hw v)) ∧
  (entry C.word c i.val < m*w ∧ entry C.index c i.val < m*w ∧ e < 3*(m*w) ∧
    C.owner.getD e (3,0) = (c.val,i.val) ∧ sameUndirBool u.val v.val ends.1.val ends.2.val = true)

abbrev LocalOK {m w : Nat} (hm : 2 ≤ m) (hw : 0 < w) (hn : 0 < m*w)
    (E : LayerEdgeTables m w) (C : Tables) (u : Fin (m*w)) : Prop :=
  let f := successor hn C
  (∀ c b : Fin 3, c ≠ b → f c u ≠ f b u ∧ f b (f c u) ≠ u) ∧
  (∀ j : Fin 4, ∃ c : Fin 3, Inc (f c) u (across hw E u j)) ∧
  ∃ c : Fin 3, Inc (f c) u (above hm hw E u)

def scanFin {n : Nat} (p : Fin n → Bool) :=
  allLt n fun i => if h : i<n then p ⟨i,h⟩ else false

theorem scanFin_sound {n : Nat} {p : Fin n → Bool} (h : scanFin p = true) (i : Fin n) :
    p i = true := by
  have hi := (allLt_iff n _).mp h i.val i.isLt
  simpa only [dite_eq_left i.isLt] using hi

def scan {m w : Nat} (hm : 2 ≤ m) (hw : 0 < w) (E : LayerEdgeTables m w) (C : Tables) : Bool :=
  let hn := Nat.mul_pos (show 0 < m by omega) hw
  decide (3 ≤ m*w) && decide (Lengths (m*w) w C) &&
    scanFin (fun x => decide (TwistOK E x)) &&
    scanFin (fun u => decide ((∀ c, RowOK hw hn E C c u) ∧ LocalOK hm hw hn E C u))

noncomputable def scanWitness {m w : Nat} (hm : 2 ≤ m) (hw : 0 < w) (E : LayerEdgeTables m w)
    (C : Tables) (h : scan hm hw E C = true) :
    TransverseLayerWitness m w hm hw E.fibre E.twist.get := by
  let hn := Nat.mul_pos (show 0 < m by omega) hw
  simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨n3,_⟩,ht⟩,hv⟩ := h
  have tz (x : Fin w) : TwistOK E x := of_decide_eq_true (scanFin_sound ht x)
  have rows (u : Fin (m*w)) : (∀ c, RowOK hw hn E C c u) ∧ LocalOK hm hw hn E C u :=
    of_decide_eq_true (scanFin_sound hv u)
  let twist : Iso (Fin w) (Fin w) :=
    ⟨E.twist.get,E.inverseTwist.get,fun x => (tz x).1,fun x => (tz x).2.1⟩
  let e (c : Fin 3) : Iso (Fin (m*w)) (Fin (m*w)) :=
    ⟨word hn C c,index hn C c,fun i => ((rows i).1 c).1.1,fun i => ((rows i).1 c).1.2⟩
  let f := successor hn C
  have step (c i) : f c ((e c).f i) = (e c).f (cycNext hn i) := by
    change word hn C c (cycNext hn ((e c).g ((e c).f i))) = _
    rw [(e c).gf]
  refine writeSystem twist.bij (fun he x => (tz x).2.2 he) n3 (direction C) (flatLayout hw) ?_
  refine { f := f, order := e, follows := step, legal := ?_, unique := ?_, cover := ?_, direct := ?_ }
  · intro c a
    obtain ⟨i,rfl⟩ := (e c).bij.2 a
    rw [step]
    exact ((rows i).1 c).2.1.1
  · intro c b a v hc hb
    by_cases he : c=b
    · exact he
    · have ha := (rows a).2.1 c b he
      have hv' := (rows v).2.1 c b he
      change f c a ≠ f b a ∧ f b (f c a) ≠ a at ha
      change f c v ≠ f b v ∧ f b (f c v) ≠ v at hv'
      rcases hc with h | h <;> rcases hb with j | j <;> grind
  · exact generators hm hw E (fun a b => ∃ c, Inc (f c) a b)
      (fun _ _ ⟨c,hc⟩ => ⟨c,hc.elim Or.inr Or.inl⟩)
      (fun u j => (rows u).2.2.1 j) (fun u => (rows u).2.2.2)
  · intro c a
    obtain ⟨i,rfl⟩ := (e c).bij.2 a
    rw [step]
    exact ((rows i).1 c).2.1.2

end Mirror

/-- A bounded number of indexed reads per vertex. The lists are converted once.
    Compiled array lookup takes constant time. Kernel evaluation also works
    with the logical list representation of the arrays. -/
def checkTransverseLayer {m w : Nat} (hm : 2 ≤ m) (hw : 0 < w)
    (E : LayerEdgeTables m w) (cert : SexticCert) (dir0 dir1 dir2 : List Bool) : Bool :=
  Mirror.scan hm hw E (Mirror.tables (m*w) w cert dir0 dir1 dir2)

theorem checkTransverseLayer_sound {m w : Nat} (hm : 2 ≤ m) (hw : 0 < w)
    (E : LayerEdgeTables m w) (cert : SexticCert) (dir0 dir1 dir2 : List Bool)
    (h : checkTransverseLayer hm hw E cert dir0 dir1 dir2 = true := by decide) :
    TransverseLayerDecomp m w hm hw E.fibre E.twist.get :=
  ⟨Mirror.scanWitness hm hw E _ h⟩

end AlspachSixReg
