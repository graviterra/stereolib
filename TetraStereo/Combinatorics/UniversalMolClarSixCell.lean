import TetraStereo.Combinatorics.UniversalMolClarSixPool
import TetraStereo.Combinatorics.UniversalMolClarSixTrades

/-! # A 39-dimensional cube in a single physical Z fiber

Split mass 1/39 between the two ensembles in each certified
trade. At the center every component has weight 1/78. Moving
inside the cube preserves positivity and normalization.
-/
namespace TetraStereo.Clar.Patch50.Cell
open Finset Six Quantum Inertia
open scoped Classical
noncomputable section

abbrev Param := Fin 39 → ℝ
abbrev Index := Fin 39 ⊕ Fin 39
abbrev Space := Bits Idx
abbrev width := Fintype.card (Index × Fin 2)
abbrev Density := Obs Space
abbrev Reading := Density →ₗ[ℝ] ℝ

theorem width_eq : width = 156 := by simp [width,Index]

def atom : Index → Ens Space 2 :=
  Sum.elim (fun j => (trade j).linked) (fun j => (trade j).swap.linked)

def radius := (78:ℝ)⁻¹
def Inside (x : Param) := ∀ j, |x j| ≤ radius
def rates (x : Param) : Index → ℝ :=
  Sum.elim (fun j => radius + x j) (fun j => radius - x j)

def state (x : Param) := pool atom (rates x)
def center := state 0

def perturb : Param →ₗ[ℝ] Density where
  toFun x := ∑ j, x j • (gram (trade j).linked - gram (trade j).swap.linked)
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' t x := by simp [smul_sum,smul_smul]

theorem rate_sum (x : Param) : ∑ k, rates x k = 1 := by
  rw [Fintype.sum_sum_type]
  simp [rates,sum_add_distrib,sum_sub_distrib,radius]
  ring

theorem inside_zero : Inside 0 := by intro j; norm_num [radius]

theorem shrink (x : Param) : ∃ t : ℝ, t ≠ 0 ∧ Inside (t • x) := by
  obtain ⟨j,_,m⟩ := univ.exists_max_image (fun i => |x i|) univ_nonempty
  let t := radius / (|x j| + 1)
  have p : 0 < t := div_pos (by norm_num [radius]) (by positivity)
  have l : t * (|x j| + 1) = radius := div_mul_cancel₀ _ (by positivity)
  refine ⟨t,p.ne',fun i => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos p,←l]
  exact mul_le_mul_of_nonneg_left ((m i (mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)) p.le

variable {x : Param}

theorem Inside.positive (h : Inside x) : ∀ j, 0 ≤ rates x j := by
  rintro (i|i)
  · change 0 ≤ radius + x i
    linarith [(abs_le.mp (h i)).1]
  exact sub_nonneg.mpr (abs_le.mp (h i)).2

theorem drawn (x : Param) : Support.Drawn G.edge (state x) := by
  apply pool_drawn
  rintro (i|i)
  · exact (trade_legal i).drawn
  exact (trade_legal i).swap.drawn

theorem real (x : Param) : RealColumns (state x) := by
  apply pool_real
  rintro (i|i)
  · exact (trade i).real
  exact (trade i).swap.real

theorem Inside.energy (h : Inside x) : Quantum.energy (state x) = 1 := by
  apply pool_energy h.positive (rate_sum x)
  rintro (i|i)
  · exact (trade_overlap i).unit
  exact (trade_overlap i).swap.unit

theorem Inside.difference (h : Inside x) : gram (state x) - gram center = perturb x := by
  rw [center,state,state,pool_gram _ h.positive,pool_gram _ inside_zero.positive]
  simp only [Fintype.sum_sum_type,atom,rates,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
    ←sum_add_distrib,←sum_sub_distrib,perturb,LinearMap.coe_mk,AddHom.coe_mk]
  apply sum_congr rfl
  intro j _
  simp only [add_smul,sub_smul,smul_sub,zero_smul]
  abel

assert_kernel_only shrink
assert_kernel_only drawn
assert_kernel_only real
assert_kernel_only Inside.energy
assert_kernel_only Inside.difference
end
end TetraStereo.Clar.Patch50.Cell
