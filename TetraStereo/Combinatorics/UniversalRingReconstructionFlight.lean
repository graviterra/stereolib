import TetraStereo.Combinatorics.UniversalRingReconstructionCell

/-!
# Separating straight perturbations by their relative velocities

Equality of squared distances along a sequence of nonzero times approaching
zero forces the quadratic terms to agree. Consequently any finite family
with distinct velocity tables is separated for all small positive times.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Recover
open HexagonStrip Filter Topology Set
noncomputable section

def fly {I : Type} (p v : I → V) (t : ℝ) (a : I) := p a + t • v a

theorem fly_zero {I : Type} (p v : I → V) : fly p v 0 = p := by
  funext i
  simp [fly]

theorem fly_cont {I : Type} (p v : I → V) : Continuous (fly p v) := by
  unfold fly
  fun_prop

private theorem separate {a b c d : ℝ} (ne : b ≠ d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t*a+t^2*b ≠ t*c+t^2*d := by
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  by_cases h : a = c
  · filter_upwards [pos] with t ht e
    exact ne (mul_left_cancel₀ (pow_ne_zero 2 ht.ne') (add_left_cancel (h ▸ e :
      t*c+t^2*b = t*c+t^2*d)))
  have ct : Continuous (fun t : ℝ => (a-c)+t*(b-d)) := by fun_prop
  have nz : (a-c)+(0:ℝ)*(b-d) ≠ 0 := by simpa [sub_eq_zero] using h
  have near : ∀ᶠ t in 𝓝 (0:ℝ), (a-c)+t*(b-d) ≠ 0 :=
    (ct.tendsto 0).eventually (eventually_ne_nhds nz)
  filter_upwards [pos,near.filter_mono nhdsWithin_le_nhds] with t ht diff e
  exact (mul_ne_zero ht.ne' diff) (by linarith)

variable {I : Type}

theorem fly_square (p v : I → V) (t : ℝ) (ij : I × I) :
    table (fly p v t) ij = table p ij +
      (t * (2 * inner ℝ (p ij.1-p ij.2) (v ij.1-v ij.2)) + t^2 * table v ij) := by
  simp only [table,fly,add_sub_add_comm,← smul_sub,norm_add_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem separate_flights (p : I → V) {v w : I → V} (ne : table v ≠ table w) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), table (fly p v t) ≠ table (fly p w t) := by
  obtain ⟨ij,diff⟩ := Function.ne_iff.mp ne
  filter_upwards [separate (a := 2 * inner ℝ (p ij.1-p ij.2) (v ij.1-v ij.2))
    (c := 2 * inner ℝ (p ij.1-p ij.2) (w ij.1-w ij.2)) diff] with t ht eq
  have e := congrFun eq ij
  rw [fly_square,fly_square] at e
  exact ht (add_left_cancel e)

assert_kernel_only fly_zero
assert_kernel_only fly_cont
assert_kernel_only fly_square
assert_kernel_only separate_flights

end
end TetraStereo.Combinatorics.RingBoundary.Recover
