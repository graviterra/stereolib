import TetraStereo.Engine.RingRotorSplitBiasNewEpochTrace

/-! # The stopping construction realizes finite product probabilities and the deterministic embedding -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open BrownianPath
variable {a t : ℝ} {ω : BrownianPath}

variable [IsProbabilityMeasure μ] {N M : ℕ} {d u L : ℝ}

theorem sampled_atom (P : Process μ ℱ B) (ha : 0 < a)
    (hu : u ∈ Ioo (0:ℝ) 1) (hd : exp (2*d*a) = (1+u)/(1-u)) (w : Word N) :
    ((P.law d).map (sampled ha N)).real {w} = ∏ i, chance u (w i) := by
  have hh (n : ℕ) (hn : n ≤ N) :
      (P.law d).real (agree ha w n) = ∏ j ∈ Finset.range n, chance u (codebit w j) := by
    induction n with
    | zero => simp [agree_zero]
    | succ n ih =>
      have hs : ∀ᵐ ω ∂P.law 0, ω ∈ agree ha w n → (epoch ha n).value ω = a * height w n :=
        ((epoch ha n).done_ae P 0).mono fun _ hw => agree_value ha w (by omega) hw
      obtain ⟨hm,hk⟩ := agree_known ha w n
      rw [agree_succ,(epoch ha n).binary_mass P ha hu hd hm hk hs,ih (by omega),
        Finset.prod_range_succ,mul_comm]
  rw [map_measureReal_apply (sampled_meas ..) (measurableSet_singleton _),← agree_full,
    hh N le_rfl,← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => by simp [codebit,i.isLt]

theorem sampled_embedded (P : Process μ ℱ B) (d : ℝ) (hL : 0 < L) (hn : M ≤ N) :
    let ha : 0 < 1/L := by positivity
    ∀ᵐ ω ∂P.law d, ∃ τ, Embedded (sampled ha N ω) L M (track atTime ω) τ := by
  intro ha
  filter_upwards [ae_all_iff.mpr (fun n => (epoch ha n).done_ae P d)] with ω hw
  let τ := fun n => (epoch ha n).tick ω
  have hτ : Monotone τ :=
    monotone_nat_of_le_succ (fun n => ((epoch ha n).earlier ha (hw (n+1))).2)
  have hs (n : ℕ) (h : n ≤ M) : height (sampled ha N ω) n = L*track atTime ω (τ n) := by
    have he := agree_value ha (sampled ha N ω) (h.trans hn) (hw n)
      (fun j hj => by simp [sampled,codebit,hj.trans_le (h.trans hn)])
    change atTime (τ n) ω = _ at he
    rw [track,he]
    field_simp
  refine ⟨τ,rfl,hτ.monotoneOn _,hs,?_⟩
  intro j hj s h
  have hu : 0 ≤ s := ((epoch ha j).stop.nonnegative _ (hw j)).trans h.1
  have hv := (epoch ha j).distance_le ha (hw (j+1)) ⟨hu,h.2⟩
  rw [Epoch.distance,cap,if_pos (show ω ∈ reached (epoch ha j).tick (epoch ha j).done s
    from ⟨hw j,h.1⟩)] at hv
  rw [hs j hj.le,← mul_sub,abs_mul,abs_of_pos hL]
  exact (mul_le_mul_of_nonneg_left hv hL.le).trans_eq (by field_simp)

assert_kernel_only sampled_atom
assert_kernel_only sampled_embedded
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
