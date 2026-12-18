import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteCharge

/-! # A measurement-independent strict bound from compact partial-moment equations -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section

def space := domain ∩ {x : Box | Narrow (Batch.read x)}

theorem space_live : space.Nonempty := by
  refine ⟨write (fun _ => vx),?_,?_⟩
  · intro i; rw [read_write]; norm_num [inner,vx]
  left
  intro i j k
  rw [read_write]
  norm_num [normal,inner,vx]

theorem positive_minimum (A B : Mask) :
    ∃ d : ℝ, 0 < d ∧ (A ⊆ B → ∀ u, Narrow u →
      (∀ i, inner (u i) (u i) = 1) → d ≤ discrepancy A B u) := by
  by_cases p : A ⊆ B
  · have cont : Continuous (fun x : Box => discrepancy A B (Batch.read x)) :=
      ((charge_cont _ _).add (charge_cont _ _)).add (charge_cont _ _)
    obtain ⟨x,h,q⟩ := (domain_compact.inter_right narrow_closed).exists_isMinOn
      space_live cont.continuousOn
    refine ⟨_,discrepancy_pos p (Batch.read x) h.2 h.1,fun _ u e t => ?_⟩
    have k : write u ∈ space := by
      constructor
      · intro i; rw [read_write]; exact t i
      change Narrow (Batch.read (write u))
      rwa [read_write]
    have r : discrepancy A B (Batch.read x) ≤ discrepancy A B (Batch.read (write u)) := q k
    rwa [read_write] at r
  exact ⟨1,by norm_num,fun a => (p a).elim⟩

theorem uniform :
    ∃ d : ℝ, 0 < d ∧ ∀ A B, A ⊆ B → ∀ u, Narrow u →
      (∀ i, inner (u i) (u i) = 1) → d ≤ discrepancy A B u := by
  choose d p q using positive_minimum
  have e (A : Mask) : ∃ B, ∀ Y, d A B ≤ d A Y := by
    obtain ⟨B,_,t⟩ := exists_min_image univ (d A) univ_nonempty
    exact ⟨B,fun Y => t Y (mem_univ _)⟩
  choose B b using e
  obtain ⟨A,_,a⟩ := exists_min_image univ (fun X => d X (B X)) univ_nonempty
  refine ⟨d A (B A),p A (B A),fun X Y g u e t => ?_⟩
  have k : d A (B A) ≤ d X (B X) := a X (mem_univ _)
  exact k.trans ((b X Y).trans (q X Y g u e t))

def defect := uniform.choose
theorem defect_pos : 0 < defect := uniform.choose_spec.1

def count : ℝ := Fintype.card Mask
def cost : ℝ := count * 3 * (15/4)
def tilt := defect / (4*cost)
def exchange := tilt / cost

theorem count_pos : 0 < count := by unfold count; positivity
theorem cost_pos : 0 < cost := by unfold cost; have h := count_pos; positivity
theorem tilt_pos : 0 < tilt := div_pos defect_pos (mul_pos (by norm_num) cost_pos)
theorem exchange_pos : 0 < exchange := div_pos tilt_pos cost_pos

def bound := max (1/2) (1 + 2*tilt^2 - exchange*defect)
theorem bound_pos : 0 < bound := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)

theorem payment : exchange * cost = tilt := div_mul_cancel₀ _ cost_pos.ne'

theorem bound_lt : bound < 1 := by
  apply max_lt (by norm_num)
  have e : exchange*defect = 4*tilt^2 := by
    have m : tilt*(4*cost) = defect := div_mul_cancel₀ _ (mul_pos (by norm_num) cost_pos).ne'
    calc
      _ = exchange * (tilt * (4*cost)) := by rw [m]
      _ = 4 * (exchange*cost) * tilt := by ring
      _ = _ := by rw [payment]; ring
  linarith only [e,pow_pos tilt_pos 2]

assert_kernel_only uniform
assert_kernel_only bound_pos
assert_kernel_only bound_lt

end
end TetraStereo.Clar.Affinity.Route
