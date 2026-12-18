import TetraStereo.Combinatorics.UniversalMolClarSixSelectTable

/-! # One or two probabilities chosen from the common-axis data
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Quantum Inertia Six.Selection
open scoped Classical ComplexConjugate
noncomputable section

open Support

theorem conditioned {v : State → ℂ} (h : Drawn G.edge (vector v)) :
    (∃ t : Knobs, reads (data v) (ratios false t)) ∧
    (∃ w : Detector,
      (∃ t : Knobs, w = ratios true t ∨ w = wing pivot t) ∧
      identifies (data v) w pairLabels ∧
      (¬Exceptional v → identifies (data v) w {first Idx})) := by
  by_cases n : Exceptional v
  · obtain ⟨x,y,a,b,rfl⟩ := n
    obtain ⟨m,t,g⟩ := disk_table x y
    exact ⟨m,_,⟨t,Or.inr rfl⟩,g,fun r => (r ⟨x,y,a,b,rfl⟩).elim⟩
  have k : {D | consistentWith (data v) D}.Finite := by
    rw [show {D | consistentWith (data v) D} = rays v from Set.ext fun _ => consistentWith_iff]
    exact by_contra fun m => n ((infinite_iff h).mp m)
  obtain ⟨m,t,g⟩ := finite_table k
  refine ⟨m,_,⟨t,Or.inl rfl⟩,?_,fun _ => g⟩
  intro D E d e p
  exact g D E d e (fun a h => p a (by simp [Set.mem_singleton_iff.mp h,pairLabels]))

def admissible (μ : State → ℝ) := ∃ v : State → ℂ, Drawn G.edge (vector v) ∧ μ = data v

/-- Both schedules are chosen solely from the common-Z table.
The real schedule uses the first outcome alone. The complex
schedule uses only that outcome unless the fiber is infinite. -/
theorem schedules :
    ∃ realPlan fullPlan : (State → ℝ) → Detector,
      (∀ μ, Product.Basis (setting (realPlan μ)) ∧
        (∀ z, Product.IsReal (setting (realPlan μ) z)) ∧ Product.Basis (setting (fullPlan μ))) ∧
      ∀ v : State → ℂ, Drawn G.edge (vector v) →
        reads (data v) (realPlan (data v)) ∧
        identifies (data v) (fullPlan (data v)) pairLabels ∧
        (¬Exceptional v → identifies (data v) (fullPlan (data v)) {first Idx}) := by
  have ex (μ : State → ℝ) :
      ∃ (t : Knobs) (w : Detector), admissible μ →
        reads μ (ratios false t) ∧ identifies μ w pairLabels ∧
        ({D | consistentWith μ D}.Finite → identifies μ w {first Idx}) := by
    by_cases a : admissible μ
    · obtain ⟨v,h,rfl⟩ := a
      obtain ⟨⟨t,k⟩,w,_,b,e⟩ := conditioned h
      refine ⟨t,w,fun _ => ⟨k,b,fun m => e (fun p => ?_)⟩⟩
      exact infinite p (m.subset fun _ o => consistentWith_iff.mpr o)
    exact ⟨0,0,fun h => (a h).elim⟩
  choose t w g using ex
  refine ⟨fun μ => ratios false (t μ),w,fun μ => ⟨basis _,real_ratios _,basis _⟩,?_⟩
  intro v h
  obtain ⟨a,b,c⟩ := g (data v) ⟨v,h,rfl⟩
  refine ⟨a,b,fun n => c ?_⟩
  rw [show {D | consistentWith (data v) D} = rays v from Set.ext fun _ => consistentWith_iff]
  exact by_contra fun m => n ((infinite_iff h).mp m)

assert_kernel_only conditioned
assert_kernel_only schedules
end
end TetraStereo.Clar.Patch50.Rigidity
