import TetraStereo.Engine.RingRotorSplitBiasNewOccupancy

/-! # Recovering actual counts by the occupied cells of deterministic meshes -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {c d a x : ℝ}
open SplitTime

open GridWeight Extrema

def occupied (c d : ℝ) := (vacant c d)ᶜ.indicator (fun _ => (1:ℝ))
def actualTurns (c d : ℝ) (ω : BrownianPath) := (turnsSeen atTime c d ω : ℝ)
def occupiedMesh (c d : ℝ) (n : ℕ) (ω : BrownianPath) :=
  ∑ j ∈ Finset.range (n+1), occupied (grid c d n j) (grid c d n (j+1)) ω

theorem grid_point_pos (hc : 0 < c) (hd : c < d) (n j : ℕ) :
    0 < grid c d n j := by
  have hp := sub_pos.mpr hd
  unfold grid
  positivity

theorem actualTurns_eq {ω : BrownianPath} (hw : Extrema.Path (track atTime ω))
    (hc : 0 < c) (hd : c < d) :
    actualTurns c d ω = ((turns (track atTime ω) c d).ncard : ℝ) := by
  rw [actualTurns,turnsSeen,Switch.count_eq (Y := orientation atTime) (ω := ω) hw
    (fun _ _ => rfl) hc hd]

theorem occupied_nonneg (c d : ℝ) (ω : BrownianPath) : 0 ≤ occupied c d ω := by
  simp only [occupied,indicator]
  split <;> norm_num

theorem occupied_bound (c d : ℝ) (ω : BrownianPath) :
    occupied c d ω ≤ actualTurns c d ω := by
  by_cases h : turnsSeen atTime c d ω = 0
  · simp [occupied,vacant,h,actualTurns]
  have hp : 1 ≤ turnsSeen atTime c d ω := Nat.pos_of_ne_zero h
  simp [occupied,vacant,h,actualTurns,hp]

theorem occupied_upper {ω : BrownianPath} (hw : Extrema.Path (track atTime ω))
    (hc : 0 < c) (hd : c < d) (n : ℕ) :
    occupiedMesh c d n ω ≤ actualTurns c d ω := by
  let r := grid c d n
  let f := track atTime ω
  have h : ∀ m : ℕ, (∑ i ∈ Finset.range m, occupied (r i) (r (i+1)) ω) ≤
      ((turns f c (r m)).ncard : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hr : c ≤ r m := by
        have h := (strictMono_nat_of_lt_succ (grid_lt hd n)).monotone (Nat.zero_le m)
        simpa using h
      rw [Finset.sum_range_succ,hw.turns_count_add hc hr (grid_lt hd n m).le,Nat.cast_add]
      exact add_le_add ih ((occupied_bound _ _ _).trans_eq
        (actualTurns_eq hw (grid_point_pos hc hd n m) (grid_lt hd n m)))
  rw [actualTurns_eq hw hc hd]
  simpa [r] using h (n+1)

theorem occupied_exact {ω : BrownianPath} (hw : Extrema.Path (track atTime ω))
    (hc : 0 < c) (hd : c < d) :
    ∀ᶠ n in atTop, occupiedMesh c d n ω = actualTurns c d ω := by
  obtain ⟨ε,he,h⟩ := hw.mesh_count hc hd.le
  filter_upwards [grid_small c d he] with n hn
  refine le_antisymm (occupied_upper hw hc hd n) ?_
  rw [actualTurns_eq hw hc hd,← h (n+1) (grid c d n) (grid_zero ..) (grid_end ..)
    (fun i _ => grid_lt hd n i) (fun i _ => hn i),Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  have hr := grid_point_pos hc hd n i
  have hi := grid_lt hd n i
  split
  · rw [Nat.cast_zero]
    exact occupied_nonneg ..
  rename_i hm
  have hu : ω ∈ (vacant (grid c d n i) (grid c d n (i+1)))ᶜ := by
    intro h'
    have hx := actualTurns_eq hw hr hi
    rw [actualTurns,show turnsSeen _ _ _ ω = 0 from h',Nat.cast_zero,
      eq_comm, Nat.cast_eq_zero,ncard_eq_zero (hw.turns_finite hr hi.le)] at hx
    exact hm (hw.unchanged hr hi.le hx).symm
  rw [occupied,indicator_of_mem hu,Nat.cast_one]

assert_kernel_only occupied_exact
end TetraStereo.Engine.RingSaddle.Wiener
