import TetraStereo.Engine.RingRotorSplitMatrixRotFinite

/-! # Quasi-invariance of the full laboratory bath for finite shifts -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

namespace Joint
variable {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L)


open MeasureTheory ProbabilityTheory Power GaussianBound


def Admits (μ : Measure (Bath (Fin 2))) (κ : ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ d : Bath (Fin 2), (∀ i, Summable (fun n => cost κ (s n) (d (i,n)))) →
    μ.map (fun w => d + w) ≪ μ

theorem gaussian_admits : Admits (white (Fin 2 × ℕ)) 2 (fun _ => 0) := by
  intro d hd
  have he : Summable (fun j => d j ^ 2) := by
    rw [summable_prod_of_nonneg (fun _ => sq_nonneg _),
      and_iff_left ((hasSum_fintype _).summable)]
    simpa [cost] using hd
  have h := (innovation (G := id) (F := fun w => d+w) (h := d) measurable_id
    measurable_id (fun _ => rfl) (fun _ => rfl)).1.mpr he
  simpa using h

variable {μ : Measure (Bath (Fin 2))} {s : ℕ → ℝ}

theorem cusp_admits [IsProbabilityMeasure μ] (P : Robust.Cusp) (hs : ∀ n, 0 ≤ s n)
    (hi : iIndepFun (fun j (w : Bath (Fin 2)) => w j) μ)
    (hm : ∀ j : Fin 2 × ℕ, μ.map (fun w => w j) = P.noise (s j.2)) :
    Admits μ P.κ s := by
  intro d hd
  let e : ℕ ≃ (Fin 2 × ℕ) := Classical.choice inferInstance
  have hh : Summable (fun j => cost P.κ (s j.2) (d j)) := by
    rw [summable_prod_of_nonneg (fun _ => cost_nonneg (hs _) _ _),
      and_iff_left ((hasSum_fintype _).summable)]
    exact hd
  have he := (P.equivalent (X := fun n (w : Bath (Fin 2)) => w (e n)) (s := fun n => s (e n).2)
    (fun n => measurable_pi_apply _) (hi.precomp (g := e) e.injective)
    (fun n => hm _) (fun n => hs _) (d ∘ e) (fun _ => 0)
    (by simp only [sub_zero]; exact hh.comp_injective e.injective)).1
  let f := fun r : ℕ → ℝ => fun j => r (e.symm j)
  have h := he.map (show Measurable f by unfold f; fun_prop)
  rw [Measure.map_map (by unfold f; fun_prop) (by fun_prop),
    Measure.map_map (by unfold f; fun_prop) (by fun_prop)] at h
  have hi' : (fun w : Bath (Fin 2) => fun j => w j) = id := rfl
  simpa only [f,Function.comp_def,Equiv.apply_symm_apply,add_zero,add_comm,
    ← Pi.add_def,hi',Measure.map_id] using h

assert_kernel_only gaussian_admits
assert_kernel_only cusp_admits
end Joint
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
