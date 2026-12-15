import TetraStereo.Combinatorics.UniversalAtlasExchange

/-!
# A single intermediate frame for two tests of size six

Exchange the first two labels of q into r. The result has nonzero
volume. It lies in the six labels made from all of r and those two
labels of q, and adding the remaining two labels of q suffices to
cover both the result and q. No fresh label or general-position
assumption is required.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip

variable {I : Type}

theorem bridge (p : I → V) (q r : Quad I) (hq : volume p q ≠ 0) (hr : volume p r ≠ 0) :
    ∃ w : Quad I, volume p w ≠ 0 ∧
      (∃ ys : List I, ys.length ≤ 6 ∧ labels q ⊆ ys ∧ labels w ⊆ ys) ∧
      (∃ ys : List I, ys.length ≤ 6 ∧ labels r ⊆ ys ∧ labels w ⊆ ys) := by
  obtain ⟨w,path,keep,sub⟩ := fill p r q hr hq [0,1]
  have a : q 0 ∈ labels w := keep (by simp)
  have b : q 1 ∈ labels w := keep (by simp)
  refine ⟨w,path.live,⟨q 2 :: q 3 :: labels w,by simp [labels_length],?_,
    fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)⟩,
    ⟨q 0 :: q 1 :: labels r,by simp [labels_length],
      fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h),sub⟩⟩
  intro i hi
  obtain ⟨k,rfl⟩ := mem_labels.mp hi
  fin_cases k <;> simp [a,b]

assert_kernel_only bridge

end TetraStereo.Combinatorics.UniversalStereo.Atlas
