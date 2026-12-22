import TetraStereo.Engine.RingRotorSplitBiasNewMolecular

/-! # Explicit finite bound on the quarter-power resolution schedule -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open SplitExit Extrema
variable {N M : ℕ} {α L c : ℝ} {w : Word N} {f : ℝ → ℝ} {τ : ℕ → ℝ}

variable [IsProbabilityMeasure μ] {T δ : ℝ} {ν : Measure (Word N)} [IsProbabilityMeasure ν]

def quarterError (α T : ℝ) :=
  4/T^4 + (4 + log (2*(1+α)^2) + 12*log T)/(4*T) + 4/T^8

theorem level_le (hT : 0 < T) (i : Number T) : (levels T hT i:ℝ) ≤ T := by
  change (↑i.val+1)/T ≤ T
  rw [div_le_iff₀ hT,← sq]
  exact (show (i.val:ℝ)+1 ≤ (⌊T^2⌋₊:ℝ) by exact_mod_cast i.isLt).trans
    (Nat.floor_le (sq_nonneg _))

theorem quarter_bound (hα : 0 < α) (ht : 0 < T) (hL : L = T^4)
    (hM : (M:ℝ) = L^3) :
    4*L^2/M + √(Fintype.card (Number T)) * cost α L M / (2*(1/T^2)) + 4/L^2 ≤
      quarterError α T := by
  have hl : 0 < L := hL ▸ pow_pos ht _
  have hm : 0 < M := by exact_mod_cast (show (0:ℝ) < M from hM.trans_gt (by positivity))
  have hc : √(Fintype.card (Number T)) ≤ T := by
    rw [Fintype.card_fin]
    exact (sqrt_le_iff.mpr ⟨ht.le,Nat.floor_le (sq_nonneg _)⟩)
  refine le_trans (b := 4*L^2/M + T*cost α L M/(2*(1/T^2)) + 4/L^2) ?_ ?_
  · have hp := cost_nonneg hα hl hm
    gcongr
  apply le_of_eq
  unfold cost Response.Clock.charge quarterError
  rw [hM,hL,← pow_mul T 4 3,show 2*((T^(4*3 : ℕ))*(1+α)^2) =
    2*(1+α)^2*T^(4*3:ℕ) by ring,log_mul (by positivity) (by positivity),log_pow]
  norm_num
  field_simp
  ring

theorem quarter_tv (P : Process μ ℱ B) (hα : 0 < α) (ht : 0 < T) (ht' : 2 ≤ T)
    (hL : L = T^4) (hM : (M:ℝ) = L^3) (hn : M ≤ N)
    (hδ : δ ∈ Icc (1:ℝ) 2) (hν : Binary ν L δ)
    {E : Set (Number T → ℝ)} (hE : MeasurableSet E) :
    |(finiteLaw hα L (levels T ht) (1/T^2) ν).real E -
      ((panelLaw P (levels T ht) (1/T^2) δ).map Prod.snd).real E| ≤ quarterError α T := by
  have hl : 2 < L := hL.trans_gt (by
    apply lt_of_lt_of_le (b := (2:ℝ)^4) (by norm_num)
    gcongr)
  have hp : 0 < L := (show (0:ℝ) < 2 by norm_num).trans hl
  have hm : 0 < M := by exact_mod_cast (show (0:ℝ) < M from hM.trans_gt (by positivity))
  have hc : T*L ≤ M/(2*L) := by
    have hh : 2 ≤ T^3 := by
      apply le_trans (b := (2:ℝ)^3) (by norm_num)
      gcongr
    rw [hM,hL]
    field_simp
    exact hh
  exact (molecular_tv P hα (by positivity) hl hm hn hc (level_le ht) hδ hν hE).trans
    (quarter_bound hα ht hL hM)

assert_kernel_only quarter_tv
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
