import TetraStereo.Combinatorics.UniversalMeterDecide
import Mathlib.Tactic.Linarith

/-!
# The three-bridge example with independent uncertainty budgets

In half-displacement units (0.02 Å in the numbered example), the
two short bridges have two E jumps each of size H−d and H+d. The
long bridge has three jumps of size H and a fourth of size H+2d.
The radii below are allowances on the total of each path. Keeping
them separate distinguishes the two routes to a common placement.
-/
namespace TetraStereo.Combinatorics.Universal.Overlap

def A (H d : ℝ) := [0,2*H-2*d]
def B (H d : ℝ) := [0,2*H+2*d]
def C (H d : ℝ) := [2*d,2*H-2*d,2*H+2*d,4*H+2*d]

def close (H d r s t : ℝ) : Prop :=
  ∃ x : ℝ, 0 ≤ x ∧ (∃ a ∈ A H d, |x-a| ≤ r) ∧
    (∃ b ∈ B H d, |x-b| ≤ s) ∧ (∃ c ∈ C H d, |x-c| ≤ t)

theorem close_iff (H d r s t : ℝ) (hd : 0 < d) (hh : 4*d ≤ H)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    close H d r s t ↔
      2*d ≤ min r s + t ∨ (4*d ≤ r+s ∧ 4*d ≤ max r s + t) := by
  constructor
  · rintro ⟨x,_,⟨a,ha,ar⟩,⟨b,hb,bs⟩,c,hc,ct⟩
    rw [abs_le] at ar bs ct
    simp only [A,B,C,List.mem_cons,List.not_mem_nil,or_false] at ha hb hc
    have hrm := le_max_left r s
    have hsm := le_max_right r s
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · left
      simp only [min_def]
      rcases hc with rfl|rfl|rfl|rfl <;> split <;> linarith
    all_goals
      right
      constructor
      · linarith
      rcases hc with rfl|rfl|rfl|rfl <;> linarith
  · rintro (h|⟨u,v⟩)
    · have h₁ := min_le_left r s
      have h₂ := min_le_right r s
      refine ⟨max 0 (2*d-t),le_max_left _ _,⟨0,by simp [A],?_⟩,
        ⟨0,by simp [B],?_⟩,2*d,by simp [C],?_⟩
      all_goals rw [abs_le]; simp only [max_def]; split <;> constructor <;> linarith
    rcases max_choice r s with h|h
    · refine ⟨2*H-2*d + min r (4*d),?_,
        ⟨2*H-2*d,by simp [A],?_⟩,⟨2*H+2*d,by simp [B],?_⟩,2*H+2*d,by simp [C],?_⟩
      · simp only [min_def]; split <;> linarith
      all_goals rw [abs_le]; simp only [min_def]; split <;> constructor <;> linarith
    · refine ⟨2*H+2*d - min s (4*d),?_,
        ⟨2*H-2*d,by simp [A],?_⟩,⟨2*H+2*d,by simp [B],?_⟩,2*H-2*d,by simp [C],?_⟩
      · simp only [min_def]; split <;> linarith
      all_goals rw [abs_le]; simp only [min_def]; split <;> constructor <;> linarith

theorem uniform (H d ε : ℝ) (hd : 0 < d) (hh : 4*d ≤ H) (he : 0 ≤ ε) :
    close H d (2*ε) (2*ε) (4*ε) ↔ d/3 ≤ ε := by
  rw [close_iff _ _ _ _ _ hd hh (by linarith) (by linarith) (by linarith),min_self,max_self]
  constructor
  · rintro (h|⟨h,_⟩) <;> linarith
  exact fun h => Or.inl (by linarith)

assert_kernel_only close_iff
assert_kernel_only uniform
end TetraStereo.Combinatorics.Universal.Overlap
