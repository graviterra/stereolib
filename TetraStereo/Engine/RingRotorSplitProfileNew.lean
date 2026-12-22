import TetraStereo.Engine.RingRotorSplitAnalytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Classification of a constant half response

An infinite clock can have constant half response even though a nonempty
finite clock never can. In scaled coefficient pairs the complete list is a
diagonal first pair followed by the constant unit tail.
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile
open Inverse

/-- The actual log precision and its derivative in log inverse amplitude. -/
def energy (K : Curve) (s : ℝ) := log (K (exp (-2*s))) / 2
def slope (K : Curve) := deriv (energy K)

/-- A diagonal head followed by unit coefficients. -/
def balanced (a : ℝ) (ha : 0 < a) : ℕ → Pair
  | 0 => ⟨a,a,ha,ha⟩
  | _ + 1 => ⟨1,1,one_pos,one_pos⟩

variable {a x : ℝ}

private theorem same_tail (ha : 0 < a) (i : ℕ) :
    infoAt (balanced a ha) (i+1) = infoAt (balanced a ha) 1 := by
  have hw (n : ℕ) (j : ℕ) : window (balanced a ha) (j+1) n = window (balanced a ha) 1 n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [window,window,ih (j+1),ih 1]
      rfl
  funext y
  unfold infoAt
  simp_rw [hw _ i]

theorem unit_tail (ha : 0 < a) (hx : 0 < x) :
    infoAt (balanced a ha) 1 x = 2 / √x := by
  let S := balanced a ha
  have he := unfold_infoAt S 1 x hx
  rw [show infoAt S (1+1) = infoAt S 1 from same_tail ha 1] at he
  let z := infoAt S 1 x
  have hz : 0 < z := info_pos S 1 x hx
  change z = ((1+1)^2 + (1^2+x*1^2)*z) / (1+x+x*z) at he
  have he' := (eq_div_iff (by positivity : 1+x+x*z ≠ 0)).mp he
  have hs := Real.sqrt_pos.mpr hx
  rw [eq_div_iff hs.ne']
  change z * √x = 2
  have hsq : (z * √x)^2 = 2^2 := by
    rw [mul_pow,Real.sq_sqrt hx.le]
    linarith
  nlinarith [mul_pos hz hs]

theorem balanced_value (ha : 0 < a) (hx : 0 < x) :
    infoAt (balanced a ha) 0 x = 2*a^2 / √x := by
  rw [unfold_infoAt _ 0 x hx, add, unit_tail ha hx, Bridge.step, balanced]
  have hp := Real.sqrt_pos.mpr hx
  dsimp only
  field_simp
  linear_combination 4*(Real.sq_sqrt hx.le)

variable {K : Curve}

theorem energy_analytic (hK : AnalyticOnNhd ℝ K (Ioi 0)) (hp : Pos K) (s : ℝ) :
    AnalyticAt ℝ (energy K) s := by
  have he : AnalyticAt ℝ (fun u : ℝ => exp (-2*u)) s := by fun_prop
  have hh : AnalyticAt ℝ (fun u : ℝ => K (exp (-2*u))) s :=
    (hK _ (exp_pos (-2*s))).comp_of_eq he rfl
  exact (hh.log (hp _ (exp_pos _))).div analyticAt_const (by norm_num)

theorem balanced_energy (ha : 0 < a) :
    energy (infoAt (balanced a ha) 0) = fun s => (log (2*a^2) + s) / 2 := by
  funext s
  rw [energy,balanced_value ha (exp_pos _),log_div (by positivity) (by positivity),
    log_sqrt (exp_pos _).le,log_exp]
  ring

theorem half_of_balanced (ha : 0 < a) (s : ℝ) :
    slope (infoAt (balanced a ha) 0) s = 1/2 := by
  rw [slope,balanced_energy ha]
  exact (((hasDerivAt_id' s).const_add _).div_const _).deriv

theorem half_encoding (hK : AnalyticOnNhd ℝ K (Ioi 0)) (hp : Pos K)
    (he : ∀ s, slope K s = 1/2) :
    ∃ a : ℝ, ∃ ha : 0 < a, Agree K (infoAt (balanced a ha) 0) := by
  let a := √(K 1 / 2)
  have hp1 := hp 1 one_pos
  have ha : 0 < a := by unfold a; positivity
  have hK1 : 2*a^2 = K 1 := by
    unfold a
    rw [sq_sqrt (by positivity)]
    ring
  let d := fun s => energy K s - s / 2
  have hd (s : ℝ) : HasDerivAt d 0 s := by
    have hh : HasDerivAt (energy K) (slope K s) s := (energy_analytic hK hp s).differentiableAt.hasDerivAt
    rw [he] at hh
    simpa using hh.sub ((hasDerivAt_id' s).div_const 2)
  have hc (s : ℝ) := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) s 0
  have hk (s : ℝ) : K (exp (-2*s)) = infoAt (balanced a ha) 0 (exp (-2*s)) := by
    apply Real.log_injOn_pos (hp _ (exp_pos _)) (info_pos _ _ _ (exp_pos _))
    have hh := hc s
    have hi := congrFun (balanced_energy ha) s
    simp only [d,energy,hK1,mul_zero,exp_zero] at hh hi
    linarith
  refine ⟨a,ha,fun x hx => ?_⟩
  have hh := hk (-(log x)/2)
  rwa [show (-2:ℝ)*(-log x/2) = log x by ring,exp_log hx] at hh

theorem infinite_half_iff (S : ℕ → Pair) :
    (∀ s, slope (infoAt S 0) s = 1/2) ↔ ∃ a, ∃ ha : 0 < a, S = balanced a ha := by
  constructor
  · intro he
    obtain ⟨a,ha,h⟩ := half_encoding (analytic_info S 0) (info_pos S 0) he
    exact ⟨a,ha,(infinite_iff S _).mp h⟩
  · rintro ⟨a,ha,rfl⟩
    exact half_of_balanced ha

theorem finite_roots (hK : AnalyticOnNhd ℝ K (Ioi 0)) (hp : Pos K)
    (hn : ¬ ∀ s, slope K s = 1/2) {A : Set ℝ} (ha : IsCompact A) :
    {s ∈ A | slope K s = 1/2}.Finite := by
  by_contra hi
  obtain ⟨t,_,ht⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi ha
    (fun _ hs => hs.1)
  have hs : AnalyticOnNhd ℝ (slope K) univ := fun s _ => (energy_analytic hK hp s).deriv
  have he : ∃ᶠ s in 𝓝[≠] t, slope K s = 1/2 :=
    (accPt_iff_frequently_nhdsNE.mp ht).mono fun _ h => h.2
  exact hn fun x => hs.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
    isPreconnected_univ (mem_univ _) he (mem_univ x)

theorem record_roots (p : Pair) (l : List Pair) {A : Set ℝ} (ha : IsCompact A) :
    {s ∈ A | slope (record (p :: l)) s = 1/2}.Finite := by
  refine finite_roots (analytic_record _) (record_pos _ _) ?_ ha
  intro he
  obtain ⟨a,ha,h⟩ := half_encoding (analytic_record _) (record_pos _ _) he
  exact finite_ne_infinite _ _ _ h

theorem infinite_roots (S : ℕ → Pair) (hd : (S 1).v ≠ 1)
    {A : Set ℝ} (ha : IsCompact A) :
    {s ∈ A | slope (infoAt S 0) s = 1/2}.Finite := by
  refine finite_roots (analytic_info _ _) (info_pos _ _) ?_ ha
  rw [infinite_half_iff]
  rintro ⟨a,h,rfl⟩
  exact hd rfl

assert_kernel_only balanced_value
assert_kernel_only infinite_half_iff
assert_kernel_only record_roots
assert_kernel_only infinite_roots
end TetraStereo.Engine.RingSaddle.Profile
end
