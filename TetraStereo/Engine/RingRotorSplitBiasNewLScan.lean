import TetraStereo.Engine.RingRotorSplitBiasNewLAdvance

/-! # The laws of stopped records from a single sequence of physical simple-walk increments -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

def scan : ℕ → Bits → State × Bits
  | 0,w => (((0,0,[]),(false,0)),w)
  | 1,w => ((origin,(w 0,1)),drop 1 w)
  | j+2,w => advance (j+1) (scan (j+1) w)

/-- The unused suffix starts at the actual recorded completion time. -/
theorem scan_suffix (j : ℕ) (w : Bits) :
    (scan j w).2 = drop (scan j w).1.1.1 w := by
  induction j with
  | zero => ext; simp [scan,drop]
  | succ j ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [scan]
      let x := scan (j+1) w
      let k := (leg (j+1) x.1.2.1 x.2).1
      change drop k.2 x.2 = drop (x.1.1.1 + k.2) w
      have ht : x.2 = drop x.1.1.1 w := ih
      rw [ht]
      ext
      simp [drop,add_assoc]

theorem scan_law {j : ℕ} (hj : 1 ≤ j) :
    MeasurePreserving (scan j) stream ((oriented j).prod stream) := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      have he : MeasurePreserving (Prod.mk origin) (stepLaw 0) (oriented 1) := by
        rw [oriented,record,Measure.dirac_prod]
        exact ⟨measurable_prodMk_left,rfl⟩
      have h := (he.prod (MeasurePreserving.id stream)).comp (split_exit 0)
      convert h using 1
      funext w
      simp only [scan,Function.comp_apply,splitAtExit,first_trial,Prod.map_apply,id_eq]
    | succ j =>
      have h : 1 ≤ j+1 := by omega
      exact (advance_law h).comp (ih h)

theorem physical_law {j : ℕ} (hj : 1 ≤ j) :
    stream.map (fun w => (scan j w).1) = oriented j ∧
    stream.map (fun w => (scan j w).1.1) = record j := by
  have h := (measurePreserving_fst (μ := oriented j) (ν := stream)).comp (scan_law hj)
  exact ⟨h.map_eq, ((measurePreserving_fst (μ := record j) (ν := stepLaw 0)).comp h).map_eq⟩

/-- On one conull set, every positive-range extension succeeds, using exactly
the previously unused suffix and the current orientation. -/
theorem every_extension : ∀ᵐ w ∂stream, ∀ j, 1 ≤ j →
    let x := (scan j w).1
    let r := mirror x.2.1 (drop x.1.1 w)
    r ∈ passage j (trial j r) := by
  apply ae_all_iff.mpr
  intro j
  by_cases hj : 1 ≤ j
  · have h := ((measurePreserving_snd (μ := oriented j) (ν := stream)).comp
      (scan_law hj))
    have hq : ∀ᵐ w ∂stream, ∀ q : Bool, ∃ k, mirror q (scan j w).2 ∈ passage j k :=
      ae_all_iff.mpr fun q => ((mirror_fair q).comp h).quasiMeasurePreserving.ae
        (passage_ae j)
    filter_upwards [hq] with w hw
    intro _
    obtain ⟨k,hk⟩ := hw (scan j w).1.2.1
    rw [scan_suffix] at hk
    dsimp only
    rwa [trial_eq hk]
  exact Eventually.of_forall fun _ h => False.elim (hj h)

assert_kernel_only scan_suffix
assert_kernel_only scan_law
assert_kernel_only physical_law
assert_kernel_only every_extension
end TetraStereo.Engine.RingSaddle.Lattice.Walk
