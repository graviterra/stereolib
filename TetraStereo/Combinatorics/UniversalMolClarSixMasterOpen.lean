import TetraStereo.Combinatorics.UniversalMolClarSixMasterPencil

/-! # Open tangent constraints and one ordinary loss
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {J : Type*} {S : Finset ℂ} {n : ℕ}

theorem pencil_open (n : ℕ) (s : Finset J) :
    IsOpen {Z : J → ℂ | Pencil n (s.image Z)} := by
  simp only [origin_iff]
  exact avoid_open _ _ continuous_id continuous_const

theorem extra_open (n : ℕ) (S : Finset ℂ) :
    IsOpen {z : ℂ | Pencil n (insert z S)} := by
  have o : Continuous (more (fun i : S => i.val)) := by
    apply continuous_pi
    rintro (_|i)
    · exact continuous_id
    exact continuous_const
  let W := more (fun i : S => i.val)
  have a (z : ℂ) : univ.image (W z) = insert z S := by
    ext w
    constructor
    · intro h
      obtain ⟨(_|i),_,rfl⟩ := mem_image.mp h
      · exact mem_insert_self _ _
      exact mem_insert_of_mem i.property
    intro h
    rcases mem_insert.mp h with rfl|h
    · exact mem_image.mpr ⟨none,mem_univ _,rfl⟩
    exact mem_image.mpr ⟨some ⟨w,h⟩,mem_univ _,rfl⟩
  have e : {z : ℂ | Pencil n (insert z S)} =
      W ⁻¹' {Z | Pencil n (univ.image Z)} := by
    ext z
    simp [a]
  rw [e]
  exact (pencil_open n univ).preimage o

theorem moving_open (n : ℕ) (S : Finset ℂ) : IsOpen {z : ℂ | Avoid n S z} := by
  simpa using avoid_open n (univ : Finset S)
    (W := fun _ : ℂ => fun i : S => i.val) continuous_const continuous_id

theorem Pencil.lower (h : Pencil n S) (j : 0 < n) : RealSection (n-1) S := by
  intro P Q p q u v f s
  have t : Free (X*P) (X*Q) := by
    refine free_of_relation fun a b e => f.relation ?_
    rw [mul_left_comm,mul_left_comm (C b)] at e
    exact mul_left_cancel₀ X_ne_zero e
  refine h _ _ (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_) ?_ ?_ t ?_ ?_
  · rw [natDegree_X];omega
  · rw [natDegree_X];omega
  · intro z
    simp only [eval_mul,eval_X,map_mul,u z]
  · intro z
    simp only [eval_mul,eval_X,map_mul,v z]
  · simp [minor]
  intro z a
  have b := s z a
  simp only [secant,eval_mul,eval_X] at b ⊢
  linear_combination z*conj z*b

assert_kernel_only moving_open
assert_kernel_only Pencil.lower
end
end TetraStereo.Clar.Six.Master
