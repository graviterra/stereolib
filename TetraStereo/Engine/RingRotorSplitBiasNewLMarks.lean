import TetraStereo.Engine.RingRotorSplitBiasNewLNoise

/-! # Exact conditional mean identities against every test of the sign changes -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

theorem marked (hj : 1 ≤ i) : Marked i := by
  induction i,hj using Nat.le_induction with
  | base => exact marked_start
  | succ j hj ih =>
    intro φ
    obtain ⟨⟨a,ha⟩,u,_⟩ := ih (fun s => φ (true :: s))
    obtain ⟨⟨b,hb⟩,v,w⟩ := ih (fun s => φ (false :: s))
    refine ⟨⟨a*chance j+b*(1-chance j),?_⟩,?_,?_⟩
    · apply ((ha.pair (mean_change j)).add (hb.pair (stay j))).step hj _ rfl
      intro x
      simp only [join,changed]
      cases x.2.1 <;> simp
    · apply (((u.pair (mean_change j)).add (v.pair (stay j))).add
        ((ha.pair (noise_changed j)).add (hb.pair (noise_stayed j)))).step hj
      · intro x
        rw [latest_step]
        simp only [join,changed]
        cases x.2.1 <;> simp <;> ring
      ring
    · apply ((u.pair (mean_change j)).add (w.pair (stay j))).step hj
      · intro x
        rw [earlier_step]
        simp only [join,changed]
        cases x.2.1 <;> simp
      ring

theorem change_factor (hj : 1 ≤ i) (φ : List Bool → ℝ) (ψ : Bool → ℝ) :
    (∫ s, (match s.2.2 with
      | b :: bs => φ bs * ψ b
      | [] => 0) ∂record (i+1)) =
      (∫ s, φ s.2.2 ∂record i) * (chance i * ψ true + (1-chance i)*ψ false) := by
  obtain ⟨a,ha⟩ := (marked hj φ).1
  rw [ha.2]
  have h : Mean (stepLaw i) (fun z => ψ z.1)
      (chance i * ψ true + (1-chance i)*ψ false) := by
    apply (((mean_change i).scale (ψ true)).add ((stay i).scale (ψ false))).transfer
    · intro z
      unfold changed
      cases z.1 <;> simp
    ring
  exact ((ha.pair h).step (g := fun s => match s.2.2 with
      | b :: bs => φ bs * ψ b
      | [] => 0) hj (fun _ => rfl) rfl).2

assert_kernel_only marked
assert_kernel_only change_factor
end TetraStereo.Engine.RingSaddle.Lattice.Walk
