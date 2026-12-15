import TetraStereo.Combinatorics.UniversalEnds
import Mathlib.Tactic.LinearCombination

/-!
# Count a joint sign pattern at the distinct real roots

The three polynomials s²−s, 2−2s² and s²+s are twice the individual
indicator functions on {-1,0,1}. Multiplying the indicators turns a
single signed-root query into a joint test, even at multiple roots.
-/

namespace TetraStereo.Combinatorics.Universal

open Polynomial
variable {α : Type}

/-- A query oracle returns twice the signed root sum, so no division is needed. -/
abbrev Query (α : Type) := UP α → Branch α ℤ

def tally (query : Query α) (g : UP α) : Conditions α → Branch α ℤ
  | [] => query g
  | (p,k) :: ps =>
    let w := UP.times g p
    let sq := tally query (UP.times w p) ps
    if k = 0 then Branch.combine (fun x y => 2*x - 2*y) (tally query g ps) sq
    else if k = 1 ∨ k = -1 then
      Branch.combine (fun x y => x+k*y) sq (tally query w ps)
    else .leaf 0

noncomputable section
open Classical

def weight (ρ : α → ℝ) (x : ℝ) (g : UP α) (ps : Conditions α) : ℤ :=
  if matchAt ρ ps x then sign ((UP.spec ρ g).eval x) else 0

theorem weight_zero (ρ : α → ℝ) (x : ℝ) (g p : UP α) (ps : Conditions α) :
    2 * weight ρ x g ((p,0)::ps) =
      2 * weight ρ x g ps - 2 * weight ρ x (UP.times (UP.times g p) p) ps := by
  have hc : matchAt ρ ((p,0)::ps) x ↔ sign ((UP.spec ρ p).eval x) = 0 ∧ matchAt ρ ps x := by
    simp [matchAt]
  simp only [weight,hc,UP.spec_times,eval_mul,sign_mul]
  by_cases h : matchAt ρ ps x <;> rcases sign_cases ((UP.spec ρ p).eval x) with he|he|he <;>
    simp [h,he]

theorem weight_unit (ρ : α → ℝ) (x : ℝ) (g p : UP α) (ps : Conditions α) (k : ℤ)
    (hk : k = 1 ∨ k = -1) :
    2 * weight ρ x g ((p,k)::ps) =
      weight ρ x (UP.times (UP.times g p) p) ps + k * weight ρ x (UP.times g p) ps := by
  have hc : matchAt ρ ((p,k)::ps) x ↔ sign ((UP.spec ρ p).eval x) = k ∧ matchAt ρ ps x := by
    simp [matchAt]
  simp only [weight,hc,UP.spec_times,eval_mul,sign_mul]
  rcases hk with rfl|rfl <;> by_cases h : matchAt ρ ps x <;>
    rcases sign_cases ((UP.spec ρ p).eval x) with he|he|he <;> norm_num [h,he] <;> ring

theorem read_tally (ρ : α → ℝ) (roots : Finset ℝ) (query : Query α)
    (hq : ∀ g, (query g).read ρ = 2 * ∑ x ∈ roots, sign ((UP.spec ρ g).eval x))
    (g : UP α) (ps : Conditions α) :
    (tally query g ps).read ρ =
      2 * 2^ps.length * ∑ x ∈ roots, weight ρ x g ps := by
  induction ps generalizing g with
  | nil => simp [tally,hq,weight,matchAt]
  | cons t ps ih =>
    obtain ⟨p,k⟩ := t
    rw [tally]
    simp only [List.length_cons,pow_succ]
    by_cases hz : k = 0
    · subst k
      simp only [if_true,Branch.read_combine,ih]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      linear_combination -(2 * 2^ps.length) * weight_zero ρ x g p ps
    by_cases hu : k = 1 ∨ k = -1
    · simp only [hz,if_false,hu,if_true,Branch.read_combine,ih]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      linear_combination -(2 * 2^ps.length) * weight_unit ρ x g p ps k hu
    have none (x : ℝ) : ¬ matchAt ρ ((p,k)::ps) x := by
      intro h
      have he : sign ((UP.spec ρ p).eval x) = k := h (p,k) (by simp)
      have hc := sign_cases ((UP.spec ρ p).eval x)
      omega
    simp [hz,hu,weight,none]

end

def rootMatch (query : Query α) (ps : Conditions α) : Formula α :=
  (tally query [1] ps).choose fun k => if 0 < k then .top else .bot

theorem rootMatch_iff (ρ : α → ℝ) (roots : Finset ℝ) (query : Query α)
    (hq : ∀ g, (query g).read ρ = 2 * ∑ x ∈ roots, sign ((UP.spec ρ g).eval x))
    (ps : Conditions α) :
    (rootMatch query ps).Holds ρ ↔ ∃ x ∈ roots, matchAt ρ ps x := by
  classical
  rw [rootMatch,Branch.holds_choose,read_tally ρ roots query hq]
  have h : (∑ x ∈ roots, weight ρ x [1] ps) = ((roots.filter (matchAt ρ ps)).card : ℤ) := by
    simp [weight]
  rw [h]
  have hpos : (0:ℤ) < 2 * 2^ps.length := by positivity
  simp only [mul_pos_iff_of_pos_left hpos, Int.natCast_pos, Finset.card_pos,Finset.filter_nonempty_iff]
  split <;> simp_all

assert_kernel_only read_tally
assert_kernel_only rootMatch_iff

end TetraStereo.Combinatorics.Universal
