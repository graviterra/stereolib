import TetraStereo.Combinatorics.UniversalPackingSort

/-!
# Resolving all height ties by an arbitrarily small tilt

The first height determines every strict comparison. A sufficiently
small multiple of a second, injective height resolves the remaining
ties without changing any of these comparisons.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace

variable {I : Type} [Fintype I] {p : I → V}

theorem tilt_small (hp : Function.Injective p) (f : V) {ε : ℝ} (he : 0 < ε) :
    ∃ d : V, ‖d-f‖ < ε ∧ Function.Injective (fun i => ⟪d,p i⟫_ℝ) ∧
      ∀ i j, ⟪f,p j-p i⟫_ℝ < 0 → ⟪d,p j-p i⟫_ℝ < 0 := by
  classical
  obtain ⟨u,hu⟩ := height_injective hp
  let ratio (ij : I × I) := ⟪u,p ij.2-p ij.1⟫_ℝ / (-⟪f,p ij.2-p ij.1⟫_ℝ)
  let s := insert (‖u‖/ε) (Finset.univ.image ratio)
  obtain ⟨m,_,hm⟩ := s.exists_max_image (fun x => x) ⟨_,Finset.mem_insert_self _ _⟩
  have b : ‖u‖/ε < m+1 := (hm _ (Finset.mem_insert_self _ _)).trans_lt (lt_add_one _)
  have pos : 0 < m+1 := lt_of_le_of_lt (by positivity : 0 ≤ ‖u‖/ε) b
  let d := f+(m+1)⁻¹ • u
  have keep (i j : I) (e : ⟪f,p j-p i⟫_ℝ < 0) : ⟪d,p j-p i⟫_ℝ < 0 := by
    have r : ratio (i,j) < m+1 := (hm _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))).trans_lt (lt_add_one _)
    rw [show d = f+(m+1)⁻¹ • u by rfl,inner_add_left,real_inner_smul_left]
    have a := (div_lt_iff₀ (neg_pos.mpr e)).mp r
    have c := (inv_mul_lt_iff₀ pos).mpr a
    linarith only [c]
  refine ⟨d,?_,?_,keep⟩
  · rw [show d = f+(m+1)⁻¹ • u by rfl,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr pos),inv_mul_lt_iff₀ pos]
    exact (div_lt_iff₀ he).mp b
  intro i j e
  change ⟪d,p i⟫_ℝ = ⟪d,p j⟫_ℝ at e
  rcases lt_trichotomy ⟪f,p i⟫_ℝ ⟪f,p j⟫_ℝ with h|h|h
  · have a := keep j i (by rw [inner_sub_right]; exact sub_neg.mpr h)
    rw [inner_sub_right,e,sub_self] at a
    exact (lt_irrefl _ a).elim
  · unfold d at e
    rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,h] at e
    exact hu (mul_left_cancel₀ (inv_pos.mpr pos).ne' (add_left_cancel e))
  have a := keep i j (by rw [inner_sub_right]; exact sub_neg.mpr h)
  rw [inner_sub_right,e,sub_self] at a
  exact (lt_irrefl _ a).elim

theorem tilt_preserve (hp : Function.Injective p) (f : V) :
    ∃ d : V, Function.Injective (fun i => ⟪d,p i⟫_ℝ) ∧
      ∀ i j, ⟪f,p j-p i⟫_ℝ < 0 → ⟪d,p j-p i⟫_ℝ < 0 := by
  obtain ⟨d,_,h⟩ := tilt_small hp f zero_lt_one
  exact ⟨d,h⟩

assert_kernel_only tilt_small
assert_kernel_only tilt_preserve
end TetraStereo.Combinatorics.Universal.Packing
