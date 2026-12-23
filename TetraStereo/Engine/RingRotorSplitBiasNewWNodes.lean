import TetraStereo.Engine.RingRotorSplitBiasNewWPolygon

/-! # Uniform knots, affine cells and normalized partial sums -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
variable {n j : ℕ}

theorem polygon_index (hn : 0 < n) (t : Interval) :
    ∃ j < n, t.val*n ∈ Icc (j:ℝ) (j+1) := by
  rcases t.property.2.eq_or_lt with h|h
  · refine ⟨n-1,by omega,?_⟩
    rw [h,one_mul,Nat.cast_sub hn,Nat.cast_one]
    constructor <;> linarith
  have ht := mul_nonneg t.property.1 (Nat.cast_nonneg (α := ℝ) n)
  have h' := mul_lt_mul_of_pos_right h (show 0 < (n:ℝ) by positivity)
  rw [one_mul] at h'
  exact ⟨⌊t.val*n⌋₊,(Nat.floor_lt ht).mpr h', Nat.floor_le ht,
    (Nat.lt_floor_add_one _).le⟩

def samplePoint (n j : ℕ) : Interval :=
  ⟨min 1 ((j:ℝ)/n),le_min zero_le_one (by positivity),min_le_left ..⟩

def nodal (n : ℕ) (f : C(Interval,ℝ)) (j : ℕ) := f (samplePoint n j)

theorem samplePoint_eq (hn : 0 < n) (hj : j ≤ n) :
    (samplePoint n j).val = (j:ℝ)/n :=
  min_eq_right ((div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    (by rw [one_mul]; exact_mod_cast hj))

theorem polygon_at (hn : 0 < n) (a : ℕ → ℝ) (hj : j ≤ n) :
    polygon n a (samplePoint n j) = a j := by
  have he : (samplePoint n j).val * n = (j:ℝ) := by
    rw [samplePoint_eq hn hj,div_mul_cancel₀ _ (by positivity)]
  rcases hj.eq_or_lt with h|h
  · subst j
    have hc : ((n-1:ℕ):ℝ) = n-1 := by rw [Nat.cast_sub hn,Nat.cast_one]
    have ht : (samplePoint n n).val * n ∈ Icc (((n-1:ℕ):ℝ)) (((n-1:ℕ):ℝ)+1) := by
      rw [he,hc]
      constructor <;> linarith
    rw [polygon_eval hn a _ (by omega : n-1 < n) ht, he,hc,Nat.sub_add_cancel hn]
    ring
  rw [polygon_eval hn a _ h (by rw [he]; constructor <;> linarith),he]
  ring

theorem polygon_nodes (x : ℕ → ℝ) (n : ℕ) (v : ℝ) :
    Nodes x n v (polygon (n+1) (fun j => walkSum x j / level v n)) := by
  have hn : 0 < n+1 := Nat.succ_pos _
  constructor
  · intro j hj
    exact ⟨samplePoint (n+1) j,polygon_at hn _ hj⟩
  intro t
  obtain ⟨k,hk,ht⟩ := polygon_index hn t
  refine ⟨k,Nat.le_of_lt_succ hk,t.val*(n+1:ℕ)-k,⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩,?_⟩
  rw [polygon_eval hn _ t hk ht]
  ring

assert_kernel_only polygon_index
assert_kernel_only polygon_at
assert_kernel_only polygon_nodes
end TetraStereo.Engine.RingSaddle.Width
