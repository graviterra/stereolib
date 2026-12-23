import TetraStereo.Engine.RingRotorSplitMatrixRotSlide

/-! # A large enough finite family of usable cells absorbs the whole projected gap -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}
    {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L) {μ : Measure (Bath (Fin 2))} {p b : ℝ}

namespace Panel
variable (D : Panel)

open GaussianBound
open Split.Storage (Class white_volume)
open Split.Storage.Device (putRow put_meas)

open Split.Storage.Device (Admissible adjust_rows draws)
open Split.Storage (bilip unpack)
variable {C : ℝ} (F : Regular S C)


def stock (D : Panel) (S : Model (Fin 2)) (a : Plane) (n : ℕ) :=
  D.radius n / ‖S.P (n+1) a‖

variable {I : Finset ℕ}
include J F

theorem supply (δ : ℝ) (hI : 2*C*|δ| < ∑ j ∈ I, D.stock S a j)
    (hr : ∀ j ∈ I, 0 < D.radius j) :
    ∃ t : ℕ → ℝ, δ = ∑ j ∈ I, t j ∧
      ∀ j ∈ I, C * (|t j| * ‖S.P (j+1) a‖) < D.radius j / 2 := by
  let T := ∑ j ∈ I, D.stock S a j
  have hc := F.pos
  have ht : 0 < T := lt_of_le_of_lt (by positivity) hI
  refine ⟨fun j => D.stock S a j / T * δ,?_,?_⟩
  · rw [← sum_mul,← sum_div]
    change δ = T / T * δ
    rw [div_self ht.ne',one_mul]
  intro j hj
  have hp := H.nonzero (j+1) J.ne
  have hu := hr j hj
  have hh : 0 < D.stock S a j / T := by unfold stock; positivity
  rw [abs_mul,abs_of_pos hh]
  have h' : 2*C*|δ| < T := hI
  calc
    _ = (D.radius j / 2) * ((2*C*|δ|) / T) := by
      unfold stock
      field_simp
    _ < _ := mul_lt_of_lt_one_right (by positivity) ((div_lt_one ht).mpr h')

theorem align (x y : Phase (Fin 2)) {m : ℕ} (hm : I ⊆ range m)
    (hI : 2*C*|L (S.u y)-L (S.u x)| < ∑ j ∈ I, D.stock S a j)
    (hr : ∀ j ∈ I, 0 < D.radius j)
    {P : Noise → Prop} (hp : ∀ᵐ q ∂W, P q) :
    ∀ᵐ q ∂W, ∃ v, P v ∧
      level H L m (state S x m q) = level H L m (state S y m v) ∧
      (∀ j ∈ I, ‖unpack q j - unpack v j‖ < D.radius j / 2) ∧
      ∀ j ∉ I, unpack q j = unpack v j := by
  obtain ⟨t,ht,hb⟩ := supply J D F _ hI hr
  choose f hf hg using fun j => slide J F j (t j)
  filter_upwards [adjust_rows I f (fun j _ => hf j) hp] with q hq
  obtain ⟨v,hv,hh,he⟩ := hq
  refine ⟨v,hv,?_,fun j hj => ?_,he⟩
  · have hd : L (S.u y)-L (S.u x) = ∑ j ∈ range m,
        (line H L j (path q j) - line H L j (path v j)) := by
      rw [ht,← sum_subset hm (fun j _ hj => by
        have h : path q j = path v j := congrArg (WithLp.toLp 2) (he j hj)
        rw [h,sub_self])]
      refine sum_congr rfl fun j hj => ?_
      have h : path v j = WithLp.toLp 2 (f j (unpack q j)) :=
        congrArg (WithLp.toLp 2) (hh j hj)
      rw [h]
      exact (hg j _).1.symm
    rw [sum_sub_distrib] at hd
    rw [level_state,level_state]
    linarith
  · rw [hh j hj]
    exact (hg j _).2.trans_lt (hb j hj)

assert_kernel_only supply
assert_kernel_only align
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
