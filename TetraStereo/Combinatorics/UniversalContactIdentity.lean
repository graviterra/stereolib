import TetraStereo.Combinatorics.UniversalFlipFanPassage

/-!
# Exact contact equations for two labelled fan tips

The mixed Gram determinant gives a signed equation for the tip
separation. Squaring it and substituting both single-tip determinants
gives a circle equation independent of orientation. The signed
equation still distinguishes the two choices of relative orientation.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip
open scoped InnerProductSpace

private theorem dot_from_dist {A X Y : V} {u v w : ℝ}
    (hx : ‖A-X‖^2 = u) (hy : ‖A-Y‖^2 = v) (hxy : ‖X-Y‖^2 = w) :
    ⟪X-A,Y-A⟫_ℝ = (u+v-w)/2 := by
  have h := norm_sub_sq_real (X-A) (Y-A)
  rw [sub_sub_sub_cancel_right,norm_sub_rev X A,norm_sub_rev Y A,hx,hy,hxy] at h
  linarith only [h]

private theorem pair_det (A B C X Y : V) {s a b : ℝ}
    (ab : ‖A-B‖^2 = s) (ac : ‖A-C‖^2 = 1) (bc : ‖B-C‖^2 = 1)
    (ax : ‖A-X‖^2 = 1) (bx : ‖B-X‖^2 = 1) (cx : ‖C-X‖^2 = a)
    (ay : ‖A-Y‖^2 = 1) (by' : ‖B-Y‖^2 = 1) (cy : ‖C-Y‖^2 = b) :
    s * ((4-s)*(a+b-‖X-Y‖^2) - 2*a*b) =
      8 * det (B-A) (C-A) (X-A) * det (B-A) (C-A) (Y-A) := by
  rw [mul_assoc (8:ℝ),HexagonOrbit.mixed_gram,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,norm_sub_rev B A,norm_sub_rev C A,ab,ac,
    real_inner_comm (B-A) (C-A),real_inner_comm (C-A) (X-A),real_inner_comm (B-A) (X-A),
    dot_from_dist ab ac bc,dot_from_dist ab ax bx,dot_from_dist ab ay by',
    dot_from_dist ac ax cx,dot_from_dist ac ay cy,dot_from_dist ax ay rfl]
  ring

variable {J : Type} {p : Fin 3 ⊕ J → V} {i j : J} {s a b : ℝ}

theorem pair_identity (hi : Fits s a (p ∘ cell i)) (hj : Fits s b (p ∘ cell j)) :
    s * ((4-s)*(a+b-‖p (.inr i)-p (.inr j)‖^2) - 2*a*b) =
      8 * orient (p ∘ cell i) * orient (p ∘ cell j) := by
  obtain ⟨ab,ac,bc,ax,bx,cx⟩ := hi
  obtain ⟨_,_,_,ay,by',cy⟩ := hj
  exact pair_det (p (.inl 0)) (p (.inl 1)) (p (.inl 2)) (p (.inr i)) (p (.inr j))
    ab ac bc ax bx cx ay by' cy

private theorem eliminate_product {s a b d x y : ℝ} (hs : 0 < s) (ht : s < 4)
    (hx : x^2 = s*a*(4-s-a)/4) (hy : y^2 = s*b*(4-s-b)/4)
    (eq : s * ((4-s)*(a+b-d) - 2*a*b) = 8*x*y) :
    (4-s)*(4*a*b-(a+b-d)^2) = 4*a*b*d := by
  have sq := congrArg (fun z : ℝ => z^2) eq
  simp only [mul_pow,hx,hy] at sq
  apply mul_left_cancel₀ (mul_pos (sq_pos_of_pos hs) (sub_pos.mpr ht)).ne'
  linarith only [sq]

theorem pair_circle (hi : Fits s a (p ∘ cell i)) (hj : Fits s b (p ∘ cell j))
    (hs : 0 < s) (ht : s < 4) :
    (4-s)*(4*a*b-(a+b-‖p (.inr i)-p (.inr j)‖^2)^2) = 4*a*b*‖p (.inr i)-p (.inr j)‖^2 :=
  eliminate_product hs ht hi.det hj.det (pair_identity hi hj)

assert_kernel_only pair_identity
assert_kernel_only pair_circle

end TetraStereo.Combinatorics.Universal.Flip.Fan
