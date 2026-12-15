import TetraStereo.Combinatorics.UniversalFlipFanMotion

/-!
# Two tips with the same distances

On a fixed noncollinear triangle, equal distances to the three anchors
leave exactly the signed height to decide the tip. Consequently equal
parameters and distinct positions force opposite strict signs.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip
open scoped InnerProductSpace

private theorem dot_eq (x y u : V) (a : ‖x‖^2 = ‖y‖^2)
    (b : ‖x-u‖^2 = ‖y-u‖^2) : ⟪x,u⟫_ℝ = ⟪y,u⟫_ℝ := by
  rw [norm_sub_sq_real,norm_sub_sq_real] at b
  linarith only [a,b]

private theorem tip_eq (A B C X Y : V)
    (pos : 0 < ‖B-A‖^2 * ‖C-A‖^2 - ⟪B-A,C-A⟫_ℝ^2)
    (a : ‖A-X‖^2 = ‖A-Y‖^2) (b : ‖B-X‖^2 = ‖B-Y‖^2)
    (c : ‖C-X‖^2 = ‖C-Y‖^2)
    (h : det (B-A) (C-A) (X-A) = det (B-A) (C-A) (Y-A)) : X = Y := by
  have aux (U : V) (e : ‖U-X‖^2 = ‖U-Y‖^2) :
      ⟪X-A,U-A⟫_ℝ = ⟪Y-A,U-A⟫_ℝ := by
    apply dot_eq
    · rw [norm_sub_rev X A,norm_sub_rev Y A,a]
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,norm_sub_rev X U,norm_sub_rev Y U,e]
  have off (Z : V) : offsetTip (B-A) (C-A) (Z-A) (B-A) (C-A) = Z-A :=
    offsetTip_eq 1 (fun _ _ _ => rfl) _ _ _ pos
  suffices e : X-A = Y-A by exact sub_left_injective (b := A) e
  rw [← off X,← off Y]
  simp only [offsetTip,h,aux B b,aux C c]

variable {J : Type} {s k : ℝ} {p : (Fin 3 ⊕ J) → V} {i j : J}

theorem tied_sign (a : Fits s k (p ∘ cell i)) (b : Fits s k (p ∘ cell j))
    (hs : 0 < s) (hk : 0 < k) :
    p (.inr i) = p (.inr j) ↔ orient (p ∘ cell i) = orient (p ∘ cell j) := by
  constructor
  · intro eq
    have h : p ∘ cell i = p ∘ cell j := by
      funext r
      fin_cases r <;> first | rfl | exact eq
    rw [h]
  intro h
  exact tip_eq (p (.inl 0)) (p (.inl 1)) (p (.inl 2)) _ _ (a.area_pos hs hk)
    (a.2.2.2.1.trans b.2.2.2.1.symm) (a.2.2.2.2.1.trans b.2.2.2.2.1.symm)
    (a.2.2.2.2.2.trans b.2.2.2.2.2.symm) h

theorem tied_opp (a : Fits s k (p ∘ cell i)) (b : Fits s k (p ∘ cell j))
    (hs : 0 < s) (hk : 0 < k) (ne : p (.inr i) ≠ p (.inr j)) :
    orient (p ∘ cell i) * orient (p ∘ cell j) < 0 := by
  have eq := a.det.trans b.det.symm
  have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr (mt (tied_sign a b hs hk).mpr ne))
  nlinarith only [eq,pos]

assert_kernel_only tied_sign
assert_kernel_only tied_opp
end TetraStereo.Combinatorics.Universal.Flip.Fan
