import TetraStereo.Engine.RingRotorSplitMatrixFrame

/-! # Observable line and normalized rank-one information for rotating planar splits -/
set_option autoImplicit false
noncomputable section
open Real Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn

variable {ρ q : ℝ} {δ : ℕ → ℝ}

open MeasureTheory

def changeAngle (φ : ℕ → ℝ) (n : ℕ) := φ (n+1)-φ n

def weight (ρ : ℝ) (φ : ℕ → ℝ) (n : ℕ) :=
  exp (-energy ρ (changeAngle φ) n)

variable {S : Model (Fin 2)} {α σ : ℝ} {φ : ℕ → ℝ}

lemma rank_direction {a : Plane} {L : Plane →L[ℝ] ℝ} {w : ℕ → ℝ} {c : ℝ}
    (A : S.Axis a L w c) (hd : ¬ Summable w) :
    ∃ v : Plane, v ≠ 0 ∧ S.visible = Submodule.span ℝ {v} ∧
      ∀ x y, Tendsto (S.scaled w x y) atTop (𝓝 (c * ⟪v,x⟫_ℝ * ⟪v,y⟫_ℝ)) := by
  let v := (InnerProductSpace.toDual ℝ Plane).symm L
  have he (x : Plane) : ⟪v,x⟫_ℝ = L x := InnerProductSpace.toDual_symm_apply
  refine ⟨v,fun hv => ?_,?_,fun x y => ?_⟩
  · have hh := he a
    rw [hv,inner_zero_left,A.unit] at hh
    exact zero_ne_one hh
  · have hk : Ridge.K S.row = (Submodule.span ℝ {v})ᗮ := by
      apply Submodule.ext
      intro x
      rw [A.kernel,Submodule.mem_orthogonal_singleton_iff_inner_right,he,or_iff_right hd]
    rw [visible,hk,Submodule.orthogonal_orthogonal]
  · rw [he,he]
    exact A.rank_one hd x y

variable (H : S.Planar ρ α σ (fun n => unit (φ n)))
    (hδ : Summable (fun n => |changeAngle φ n|^4))
include H hδ

theorem reference_limit :
    ∃ a : Plane, a ≠ 0 ∧ S.Slow a ∧
      ∃ c > 0, Tendsto (fun n => ‖S.P n a‖^2 / weight ρ φ n) atTop (𝓝 c) := by
  obtain ⟨G⟩ := exists_guide H.positive H.contract hδ
  obtain ⟨m,hm⟩ := G.start
  obtain ⟨a,h₀,ha⟩ := aligned H m
  have hr := length_ratio H hm (fun _ => rfl) ha h₀
  refine ⟨a,h₀,?_,Guide.asymptotic hm (fun n => pow_pos (H.nonzero n h₀) 2) hr⟩
  have ht : Tendsto (fun n => factor ρ (theta ρ (changeAngle φ) m n)) atTop (𝓝 1) := by
    have hf : Continuous (factor ρ) := by unfold factor; fun_prop
    simpa only [factor,sin_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] using
      (hf.tendsto 0).comp (Guide.theta_small hm)
  have hu := ht.inv₀ one_ne_zero
  rw [inv_one] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [← hr n hn,inv_div]

theorem rotating_axis :
    ∃ (a : Plane) (L : Plane →L[ℝ] ℝ) (c : ℝ), 0 < c ∧
      S.Axis a L (weight ρ φ) (c*(1+α)^2/σ^2) := by
  obtain ⟨a,ha,hs,c,hc,hm⟩ := reference_limit H hδ
  obtain ⟨L,hL⟩ := H.single_axis ha hs (fun n => exp_pos _) hc hm
  exact ⟨a,L,c,hc,hL⟩

/-- The schedule begins at R₁, so the first changeAngle is φ₂−φ₁.
The two alternatives refer directly to laws of the exact position record. -/
theorem rotating :
    (Summable (weight ρ φ) → ∀ x y, S.law x ≪ S.law y) ∧
    (¬ Summable (weight ρ φ) →
      ∃ (v : Plane) (b : ℝ), v ≠ 0 ∧ 0 < b ∧ S.visible = Submodule.span ℝ {v} ∧
        (∀ x y, Tendsto (S.scaled (weight ρ φ) x y) atTop
          (𝓝 (b * ⟪v,x⟫_ℝ * ⟪v,y⟫_ℝ))) ∧
        ∃ D : Record (Fin 2) → S.visible, Measurable D ∧
          ∀ᵐ z ∂GaussianBound.white (Fin 2 × ℕ), ∀ x, D (S.positions x z) = S.kept x) := by
  obtain ⟨a,L,c,_,A⟩ := rotating_axis H hδ
  refine ⟨fun hs x y => (A.compare x y).1.mpr (.inl hs),fun hd => ?_⟩
  obtain ⟨v,hv,hs,ht⟩ := rank_direction A hd
  exact ⟨v,_,hv,A.constant,hs,ht,S.universal_decoder⟩

assert_kernel_only reference_limit
assert_kernel_only rotating_axis
assert_kernel_only rotating
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn
