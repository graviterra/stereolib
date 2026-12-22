import TetraStereo.Engine.RingRotorSplitStorageDecode

/-! # Bounded reporting errors at finite weighted width -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} {S : Schedule ι}

/-- Invalid centers can have empty cells. A cell at zero width is a singleton. -/
structure Cells (S : Schedule ι) where
  Q : ℕ → (ι → ℝ) → Set (ι → ℝ)
  regular : ∀ n r, IsOpen (Q n r) ∨ (Q n r).Subsingleton
  openFrame : ∀ n, IsOpenMap (frame S n)

namespace Cells
variable (A : Cells S)

def admissible (q r : Record ι) := ∀ n, q n ∈ A.Q n (r n)

def row (n : ℕ) : Set (ι → ℝ) := {x | ∃ r a b, a ∈ A.Q n r ∧ b ∈ A.Q n r ∧
  x = term S n a - term S n b}

def differences : Set (ι → ℝ) := {x | ∃ m : ℕ, ∃ d : Record ι,
  (∀ j < m, d j ∈ A.row j) ∧ x = ∑ j ∈ range m, d j}

lemma room (ha : ∀ n, S.a n ≠ 0) {n : ℕ} {x : ι → ℝ} (hx : x ∈ A.row n) (hn : x ≠ 0) :
    A.row n ∈ 𝓝 x := by
  obtain ⟨r,a,b,hu,hv,rfl⟩ := hx
  have ho : IsOpen (A.Q n r) := (A.regular n r).resolve_right (fun h =>
    hn (by rw [h hu hv,sub_self]))
  let f := fun y : ι → ℝ => scale S (n+1) • (y + term S n b)
  have hf : Continuous f := by unfold f; fun_prop
  have hs := scale_ne S ha (n+1)
  have he : f (term S n a - term S n b) = frame S n a := by
    funext i
    simp [f,term]
    field_simp
    ring
  have hh := (hf.tendsto _).eventually (((A.openFrame n) _ ho).mem_nhds
    (show f (term S n a - term S n b) ∈ frame S n '' A.Q n r from he ▸ ⟨a,hu,rfl⟩))
  filter_upwards [hh] with y hy
  obtain ⟨z,hz,hz'⟩ := hy
  refine ⟨r,z,b,hz,hv,?_⟩
  funext i
  simp [term,hz',f]
  field_simp
  ring

lemma absorb (ha : ∀ n, S.a n ≠ 0) {d : Record ι} {x : ι → ℝ} (hd : ∀ j, d j ∈ A.row j)
    (hx : Tendsto (fun m => ∑ j ∈ range m, d j) atTop (𝓝 x)) : x ∈ A.differences := by
  by_cases hz : ∀ j, d j = 0
  · have he : x = 0 := tendsto_nhds_unique hx (by simp [hz])
    exact ⟨0,d,fun j _ => hd j,by simp [he]⟩
  push Not at hz
  obtain ⟨j,hj⟩ := hz
  have ht := (tendsto_const_nhds (x := d j)).add ((tendsto_const_nhds (x := x)).sub hx)
  rw [sub_self,add_zero] at ht
  obtain ⟨m,hm,hm'⟩ := ((eventually_gt_atTop j).and
    (ht.eventually (A.room ha (hd j) hj))).exists
  let e := x - ∑ k ∈ range m, d k
  refine ⟨m,fun k => d k + if k = j then e else 0,?_,?_⟩
  · intro k _
    by_cases hk : k = j
    · subst k
      simp only [if_true]
      exact hm'
    · simpa [hk] using hd k
  · rw [sum_add_distrib,sum_ite_eq' _ j,if_pos (mem_range.mpr hm)]
    unfold e
    abel

assert_kernel_only room
assert_kernel_only absorb
end Cells
end TetraStereo.Engine.RingSaddle.Split.Storage
