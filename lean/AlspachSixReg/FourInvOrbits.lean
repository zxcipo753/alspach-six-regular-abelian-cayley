import AlspachSixReg.SpecGate
import AlspachSixReg.Reflection
import AlspachSixReg.MirrorExtension
import AlspachSixReg.FourInvCerts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace AlspachSixReg

theorem layeredAdj_transport_fibre {m w : Nat} {hw : 0 < w}
    {B₁ B₂ : Fin w → Fin w → Prop} {t₁ t₂ : Fin w → Fin w}
    (σ : Fin w → Fin w) (hσ : IsBijective σ)
    (hB : ∀ x y, B₁ x y ↔ B₂ (σ x) (σ y))
    (ht : ∀ x, σ (t₁ x) = t₂ (σ x))
    (h : HasSimpleThreeDecomp (m * w) (layeredAdj m w hw B₁ t₁)) :
    HasSimpleThreeDecomp (m * w) (layeredAdj m w hw B₂ t₂) := by
  let f : Fin (m * w) → Fin (m * w) := fun u =>
    Mirror.pack (Mirror.pos hw u).1 ((Nat.div_lt_iff_lt_mul hw).mpr u.isLt) (σ (Mirror.pos hw u).2)
  have hf_pos : ∀ u, Mirror.pos hw (f u) = ((Mirror.pos hw u).1, σ (Mirror.pos hw u).2) := by
    intro u
    exact Mirror.pos_pack hw _ _ _
  have hf : IsBijective f := by
    constructor
    · intro u v huv
      have hp : ((Mirror.pos hw u).1, σ (Mirror.pos hw u).2) =
          ((Mirror.pos hw v).1, σ (Mirror.pos hw v).2) :=
        (hf_pos u).symm.trans ((congrArg (Mirror.pos hw) huv).trans (hf_pos v))
      have h1 : (Mirror.pos hw u).1 = (Mirror.pos hw v).1 := (Prod.mk.inj hp).1
      have h2 : (Mirror.pos hw u).2 = (Mirror.pos hw v).2 := hσ.1 _ _ (Prod.mk.inj hp).2
      exact Mirror.pos_inj hw (Prod.ext h1 h2)
    · intro v
      obtain ⟨x, hx⟩ := hσ.2 (Mirror.pos hw v).2
      let u0 := Mirror.pack (Mirror.pos hw v).1 ((Nat.div_lt_iff_lt_mul hw).mpr v.isLt) x
      refine ⟨u0, ?_⟩
      apply Mirror.pos_inj hw
      have hu0 : Mirror.pos hw u0 = ((Mirror.pos hw v).1, x) :=
        Mirror.pos_pack hw (Mirror.pos hw v).1 ((Nat.div_lt_iff_lt_mul hw).mpr v.isLt) x
      rw [hf_pos u0, hu0, hx]
  refine HasSimpleThreeDecomp.transport f hf ?_ h
  intro u v
  simp only [layeredAdj, Mirror.Adj, Mirror.Horizontal, Mirror.Straight, Mirror.Wrap, hf_pos]
  have hwrap : ∀ a b : Nat × Fin w,
      (a.1 + 1 = m ∧ b.1 = 0 ∧ t₁ a.2 = b.2) ↔
      (a.1 + 1 = m ∧ b.1 = 0 ∧ t₂ (σ a.2) = σ b.2) := by
    intro a b
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [← ht, h3]⟩
    · rintro ⟨h1, h2, h3⟩; rw [← ht] at h3; exact ⟨h1, h2, hσ.1 _ _ h3⟩
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hw1 | hw2)
    · exact Or.inl ⟨h1, Or.inl ((hB _ _).mp h2)⟩
    · exact Or.inl ⟨h1, Or.inr ((hB _ _).mp h2)⟩
    · exact Or.inr (Or.inl ⟨h1, by rw [h2]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, by rw [h2]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((hwrap _ _).mp hw1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((hwrap _ _).mp hw2))))
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hw1 | hw2)
    · exact Or.inl ⟨h1, Or.inl ((hB _ _).mpr h2)⟩
    · exact Or.inl ⟨h1, Or.inr ((hB _ _).mpr h2)⟩
    · exact Or.inr (Or.inl ⟨h1, hσ.1 _ _ h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, hσ.1 _ _ h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((hwrap _ _).mpr hw1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((hwrap _ _).mpr hw2))))

private theorem transport_tables {m w m' : Nat} {hw : 0 < w}
    {E : LayerEdgeTables m' w} {U : List Nat} {t : Nat} (ht : t < w) (hpow : w = 8 ∨ w = 16)
    (hB : ∀ x y : Fin w, E.fibre x y ↔ xorFourAdj w U x y)
    (hT : ∀ x : Fin w, E.twist.get x = xorTwist w t ht hpow x)
    (h : HasSimpleThreeDecomp (m * w) (layeredAdj m w hw E.fibre E.twist.get)) :
    HasSimpleThreeDecomp (m * w) (layeredAdj m w hw (xorFourAdj w U) (xorTwist w t ht hpow)) :=
  layeredAdj_transport_fibre id ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩ hB hT h

private theorem extend_pair_zero {w : Nat} {hw : 0 < w} {U : List Nat}
    {E4 : LayerEdgeTables 4 w} {E3 : LayerEdgeTables 3 w} (hpow : w = 8 ∨ w = 16)
    (h4 : TransverseLayerDecomp 4 w (by decide) hw E4.fibre E4.twist.get)
    (h3 : TransverseLayerDecomp 3 w (by decide) hw E3.fibre E3.twist.get)
    (hB4 : ∀ x y : Fin w, E4.fibre x y ↔ xorFourAdj w U x y)
    (hT4 : ∀ x : Fin w, E4.twist.get x = xorTwist w 0 hw hpow x)
    (hB3 : ∀ x y : Fin w, E3.fibre x y ↔ xorFourAdj w U x y)
    (hT3 : ∀ x : Fin w, E3.twist.get x = xorTwist w 0 hw hpow x)
    (m : Nat) (hm : 3 ≤ m) :
    HasSimpleThreeDecomp (m * w) (layeredAdj m w hw (xorFourAdj w U) (xorTwist w 0 hw hpow)) := by
  by_cases hpar : m % 2 = 0
  · have hEq : 4 + 2 * ((m - 4) / 2) = m := by omega
    have hD := transport_tables hw hpow hB4 hT4 (mirror_extend_all h4 ((m - 4) / 2))
    rw [← hEq]; exact hD
  · have hEq : 3 + 2 * ((m - 3) / 2) = m := by omega
    have hD := transport_tables hw hpow hB3 hT3 (mirror_extend_all h3 ((m - 3) / 2))
    rw [← hEq]; exact hD

private theorem extend_pair_nz {w t : Nat} {hw : 0 < w} (ht : t < w) {U : List Nat}
    {E2 : LayerEdgeTables 2 w} {E3 : LayerEdgeTables 3 w} (hpow : w = 8 ∨ w = 16)
    (h2 : TransverseLayerDecomp 2 w (by decide) hw E2.fibre E2.twist.get)
    (h3 : TransverseLayerDecomp 3 w (by decide) hw E3.fibre E3.twist.get)
    (hB2 : ∀ x y : Fin w, E2.fibre x y ↔ xorFourAdj w U x y)
    (hT2 : ∀ x : Fin w, E2.twist.get x = xorTwist w t ht hpow x)
    (hB3 : ∀ x y : Fin w, E3.fibre x y ↔ xorFourAdj w U x y)
    (hT3 : ∀ x : Fin w, E3.twist.get x = xorTwist w t ht hpow x)
    (m : Nat) (hm : 2 ≤ m) :
    HasSimpleThreeDecomp (m * w) (layeredAdj m w hw (xorFourAdj w U) (xorTwist w t ht hpow)) := by
  by_cases hpar : m % 2 = 0
  · have hEq : 2 + 2 * ((m - 2) / 2) = m := by omega
    have hD := transport_tables ht hpow hB2 hT2 (mirror_extend_all h2 ((m - 2) / 2))
    rw [← hEq]; exact hD
  · have hEq : 3 + 2 * ((m - 3) / 2) = m := by omega
    have hD := transport_tables ht hpow hB3 hT3 (mirror_extend_all h3 ((m - 3) / 2))
    rw [← hEq]; exact hD

private theorem finMapBij {w : Nat} (f g : Fin w → Fin w)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y) : IsBijective f :=
  ⟨fun x y h => by rw [← hfg x, ← hfg y, h], fun y => ⟨g y, hgf y⟩⟩

private def p8_swap01 (x : Fin 8) : Fin 8 :=
  ⟨(if (x.val &&& 2) != 0 then 1 else 0) + (if (x.val &&& 1) != 0 then 2 else 0) + (if (x.val &&& 4) != 0 then 4 else 0), by
    revert x; decide⟩

private def p8_swap02 (x : Fin 8) : Fin 8 :=
  ⟨(if (x.val &&& 4) != 0 then 1 else 0) + (if (x.val &&& 2) != 0 then 2 else 0) + (if (x.val &&& 1) != 0 then 4 else 0), by
    revert x; decide⟩

private def p8_swap12 (x : Fin 8) : Fin 8 :=
  ⟨(if (x.val &&& 1) != 0 then 1 else 0) + (if (x.val &&& 4) != 0 then 2 else 0) + (if (x.val &&& 2) != 0 then 4 else 0), by
    revert x; decide⟩

private def p8_shear01 (x : Fin 8) : Fin 8 :=
  ⟨if (x.val &&& 1) != 0 then x.val ^^^ 2 else x.val, by revert x; decide⟩

private def p8_flip7 (x : Fin 8) : Fin 8 :=
  ⟨if (x.val &&& 1) != 0 then x.val ^^^ 6 else x.val, by revert x; decide⟩

private def bitPerm16 (p0 p1 p2 p3 : Nat) (x : Fin 16) : Fin 16 :=
  let b0 := if (x.val &&& 1) != 0 then (1 <<< p0) % 16 else 0
  let b1 := if (x.val &&& 2) != 0 then (1 <<< p1) % 16 else 0
  let b2 := if (x.val &&& 4) != 0 then (1 <<< p2) % 16 else 0
  let b3 := if (x.val &&& 8) != 0 then (1 <<< p3) % 16 else 0
  ⟨(b0 ^^^ b1 ^^^ b2 ^^^ b3) % 16, Nat.mod_lt _ (by decide)⟩


theorem fourInv_u1234_t0_all (m : Nat) (hm : 3 ≤ m) :
    HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (xorFourAdj 8 [1, 2, 3, 4]) (xorTwist 8 0 (by decide) (Or.inl rfl))) :=
  extend_pair_zero (Or.inl rfl) fourInv_u1234_t0_even_transverse fourInv_u1234_t0_odd_transverse
    (by decide) (by decide) (by decide) (by decide) m hm

theorem fourInv_u1234_t1_all (m : Nat) (hm : 2 ≤ m) :
    HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (xorFourAdj 8 [1, 2, 3, 4]) (xorTwist 8 1 (by decide) (Or.inl rfl))) :=
  extend_pair_nz (by decide) (Or.inl rfl) fourInv_u1234_t1_even_transverse fourInv_u1234_t1_odd_transverse
    (by decide) (by decide) (by decide) (by decide) m hm

theorem fourInv_u1234_t4_all (m : Nat) (hm : 2 ≤ m) :
    HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (xorFourAdj 8 [1, 2, 3, 4]) (xorTwist 8 4 (by decide) (Or.inl rfl))) :=
  extend_pair_nz (by decide) (Or.inl rfl) fourInv_u1234_t4_even_transverse fourInv_u1234_t4_odd_transverse
    (by decide) (by decide) (by decide) (by decide) m hm

theorem fourInv_u1234_t5_all (m : Nat) (hm : 2 ≤ m) :
    HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (xorFourAdj 8 [1, 2, 3, 4]) (xorTwist 8 5 (by decide) (Or.inl rfl))) :=
  extend_pair_nz (by decide) (Or.inl rfl) fourInv_u1234_t5_even_transverse fourInv_u1234_t5_odd_transverse
    (by decide) (by decide) (by decide) (by decide) m hm

theorem fourInv_u1247_t0_all (m : Nat) (hm : 3 ≤ m) :
    HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (xorFourAdj 8 [1, 2, 4, 7]) (xorTwist 8 0 (by decide) (Or.inl rfl))) :=
  extend_pair_zero (Or.inl rfl) fourInv_u1247_t0_even_transverse fourInv_u1247_t0_odd_transverse
    (by decide) (by decide) (by decide) (by decide) m hm

theorem fourInv_u1247_t1_all (m : Nat) (hm : 2 ≤ m) :
    HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (xorFourAdj 8 [1, 2, 4, 7]) (xorTwist 8 1 (by decide) (Or.inl rfl))) :=
  extend_pair_nz (by decide) (Or.inl rfl) fourInv_u1247_t1_even_transverse fourInv_u1247_t1_odd_transverse
    (by decide) (by decide) (by decide) (by decide) m hm

theorem fourInv_u1247_t3_all (m : Nat) (hm : 2 ≤ m) :
    HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (xorFourAdj 8 [1, 2, 4, 7]) (xorTwist 8 3 (by decide) (Or.inl rfl))) :=
  extend_pair_nz (by decide) (Or.inl rfl) fourInv_u1247_t3_even_transverse fourInv_u1247_t3_odd_transverse
    (by decide) (by decide) (by decide) (by decide) m hm

theorem fourInv_u1248_t0_all (m : Nat) (hm : 3 ≤ m) :
    HasSimpleThreeDecomp (m * 16) (layeredAdj m 16 (by decide) (xorFourAdj 16 [1, 2, 4, 8]) (xorTwist 16 0 (by decide) (Or.inr rfl))) :=
  extend_pair_zero (Or.inr rfl) fourInv_u1248_t0_even_transverse fourInv_u1248_t0_odd_transverse
    (by decide) (by decide) (by decide) (by decide) m hm

theorem fourInv_u1248_t1_all (m : Nat) (hm : 2 ≤ m) :
    HasSimpleThreeDecomp (m * 16) (layeredAdj m 16 (by decide) (xorFourAdj 16 [1, 2, 4, 8]) (xorTwist 16 1 (by decide) (Or.inr rfl))) :=
  extend_pair_nz (by decide) (Or.inr rfl) fourInv_u1248_t1_even_transverse fourInv_u1248_t1_odd_transverse
    (by decide) (by decide) (by decide) (by decide) m hm

theorem fourInv_u1248_t3_all (m : Nat) (hm : 2 ≤ m) :
    HasSimpleThreeDecomp (m * 16) (layeredAdj m 16 (by decide) (xorFourAdj 16 [1, 2, 4, 8]) (xorTwist 16 3 (by decide) (Or.inr rfl))) :=
  extend_pair_nz (by decide) (Or.inr rfl) fourInv_u1248_t3_even_transverse fourInv_u1248_t3_odd_transverse
    (by decide) (by decide) (by decide) (by decide) m hm

theorem fourInv_u1248_t7_all (m : Nat) (hm : 2 ≤ m) :
    HasSimpleThreeDecomp (m * 16) (layeredAdj m 16 (by decide) (xorFourAdj 16 [1, 2, 4, 8]) (xorTwist 16 7 (by decide) (Or.inr rfl))) :=
  extend_pair_nz (by decide) (Or.inr rfl) fourInv_u1248_t7_even_transverse fourInv_u1248_t7_odd_transverse
    (by decide) (by decide) (by decide) (by decide) m hm

theorem fourInv_u1248_t15_all (m : Nat) (hm : 2 ≤ m) :
    HasSimpleThreeDecomp (m * 16) (layeredAdj m 16 (by decide) (xorFourAdj 16 [1, 2, 4, 8]) (xorTwist 16 15 (by decide) (Or.inr rfl))) :=
  extend_pair_nz (by decide) (Or.inr rfl) fourInv_u1248_t15_even_transverse fourInv_u1248_t15_odd_transverse
    (by decide) (by decide) (by decide) (by decide) m hm

theorem fourInv_u1234_all (t : Fin 8) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 8)
      (layeredAdj m 8 (by decide) (xorFourAdj 8 [1, 2, 3, 4]) (xorTwist 8 t.val t.isLt (Or.inl rfl))) := by
  have ht_all : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
  rcases ht_all t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fourInv_u1234_t0_all m (by simpa using hm)
  · exact fourInv_u1234_t1_all m (by simpa using hm)
  · exact layeredAdj_transport_fibre p8_swap01 (finMapBij p8_swap01 p8_swap01 (by decide) (by decide)) (by decide) (by decide) (fourInv_u1234_t1_all m (by simpa using hm))
  · exact layeredAdj_transport_fibre p8_shear01 (finMapBij p8_shear01 p8_shear01 (by decide) (by decide)) (by decide) (by decide) (fourInv_u1234_t1_all m (by simpa using hm))
  · exact fourInv_u1234_t4_all m (by simpa using hm)
  · exact fourInv_u1234_t5_all m (by simpa using hm)
  · exact layeredAdj_transport_fibre p8_swap01 (finMapBij p8_swap01 p8_swap01 (by decide) (by decide)) (by decide) (by decide) (fourInv_u1234_t5_all m (by simpa using hm))
  · exact layeredAdj_transport_fibre p8_shear01 (finMapBij p8_shear01 p8_shear01 (by decide) (by decide)) (by decide) (by decide) (fourInv_u1234_t5_all m (by simpa using hm))

theorem fourInv_u1247_all (t : Fin 8) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 8)
      (layeredAdj m 8 (by decide) (xorFourAdj 8 [1, 2, 4, 7]) (xorTwist 8 t.val t.isLt (Or.inl rfl))) := by
  have ht_all : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
  rcases ht_all t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fourInv_u1247_t0_all m (by simpa using hm)
  · exact fourInv_u1247_t1_all m (by simpa using hm)
  · exact layeredAdj_transport_fibre p8_swap01 (finMapBij p8_swap01 p8_swap01 (by decide) (by decide)) (by decide) (by decide) (fourInv_u1247_t1_all m (by simpa using hm))
  · exact fourInv_u1247_t3_all m (by simpa using hm)
  · exact layeredAdj_transport_fibre p8_swap02 (finMapBij p8_swap02 p8_swap02 (by decide) (by decide)) (by decide) (by decide) (fourInv_u1247_t1_all m (by simpa using hm))
  · exact layeredAdj_transport_fibre p8_swap12 (finMapBij p8_swap12 p8_swap12 (by decide) (by decide)) (by decide) (by decide) (fourInv_u1247_t3_all m (by simpa using hm))
  · exact layeredAdj_transport_fibre p8_swap02 (finMapBij p8_swap02 p8_swap02 (by decide) (by decide)) (by decide) (by decide) (fourInv_u1247_t3_all m (by simpa using hm))
  · exact layeredAdj_transport_fibre p8_flip7 (finMapBij p8_flip7 p8_flip7 (by decide) (by decide)) (by decide) (by decide) (fourInv_u1247_t1_all m (by simpa using hm))

theorem fourInv_u1248_all (t : Fin 16) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 16)
      (layeredAdj m 16 (by decide) (xorFourAdj 16 [1, 2, 4, 8]) (xorTwist 16 t.val t.isLt (Or.inr rfl))) := by
  have ht_all : ∀ x : Fin 16, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨
            x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 := by decide
  rcases ht_all t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fourInv_u1248_t0_all m (by simpa using hm)
  · exact fourInv_u1248_t1_all m (by simpa using hm)
  · exact layeredAdj_transport_fibre (bitPerm16 1 0 2 3) (finMapBij (bitPerm16 1 0 2 3) (bitPerm16 1 0 2 3) (by decide) (by decide)) (by decide) (by decide) (fourInv_u1248_t1_all m (by simpa using hm))
  · exact fourInv_u1248_t3_all m (by simpa using hm)
  · exact layeredAdj_transport_fibre (bitPerm16 2 0 1 3) (finMapBij (bitPerm16 2 0 1 3) (bitPerm16 1 2 0 3) (by decide) (by decide)) (by decide) (by decide) (fourInv_u1248_t1_all m (by simpa using hm))
  · exact layeredAdj_transport_fibre (bitPerm16 0 2 1 3) (finMapBij (bitPerm16 0 2 1 3) (bitPerm16 0 2 1 3) (by decide) (by decide)) (by decide) (by decide) (fourInv_u1248_t3_all m (by simpa using hm))
  · exact layeredAdj_transport_fibre (bitPerm16 1 2 0 3) (finMapBij (bitPerm16 1 2 0 3) (bitPerm16 2 0 1 3) (by decide) (by decide)) (by decide) (by decide) (fourInv_u1248_t3_all m (by simpa using hm))
  · exact fourInv_u1248_t7_all m (by simpa using hm)
  · exact layeredAdj_transport_fibre (bitPerm16 3 0 1 2) (finMapBij (bitPerm16 3 0 1 2) (bitPerm16 1 2 3 0) (by decide) (by decide)) (by decide) (by decide) (fourInv_u1248_t1_all m (by simpa using hm))
  · exact layeredAdj_transport_fibre (bitPerm16 0 3 1 2) (finMapBij (bitPerm16 0 3 1 2) (bitPerm16 0 2 3 1) (by decide) (by decide)) (by decide) (by decide) (fourInv_u1248_t3_all m (by simpa using hm))
  · exact layeredAdj_transport_fibre (bitPerm16 1 3 0 2) (finMapBij (bitPerm16 1 3 0 2) (bitPerm16 2 0 3 1) (by decide) (by decide)) (by decide) (by decide) (fourInv_u1248_t3_all m (by simpa using hm))
  · exact layeredAdj_transport_fibre (bitPerm16 0 1 3 2) (finMapBij (bitPerm16 0 1 3 2) (bitPerm16 0 1 3 2) (by decide) (by decide)) (by decide) (by decide) (fourInv_u1248_t7_all m (by simpa using hm))
  · exact layeredAdj_transport_fibre (bitPerm16 2 3 0 1) (finMapBij (bitPerm16 2 3 0 1) (bitPerm16 2 3 0 1) (by decide) (by decide)) (by decide) (by decide) (fourInv_u1248_t3_all m (by simpa using hm))
  · exact layeredAdj_transport_fibre (bitPerm16 0 2 3 1) (finMapBij (bitPerm16 0 2 3 1) (bitPerm16 0 3 1 2) (by decide) (by decide)) (by decide) (by decide) (fourInv_u1248_t7_all m (by simpa using hm))
  · exact layeredAdj_transport_fibre (bitPerm16 1 2 3 0) (finMapBij (bitPerm16 1 2 3 0) (bitPerm16 3 0 1 2) (by decide) (by decide)) (by decide) (by decide) (fourInv_u1248_t7_all m (by simpa using hm))
  · exact fourInv_u1248_t15_all m (by simpa using hm)

end AlspachSixReg
