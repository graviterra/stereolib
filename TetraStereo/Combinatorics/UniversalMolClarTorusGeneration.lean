import TetraStereo.Combinatorics.UniversalMolClarTorusSegments
import TetraStereo.Combinatorics.UniversalMolClarTorusExtremes

/-! # Exact rank threshold for mixing compatible solutions

The convex hull of rank-at-most-r solutions fills the mixed fiber
exactly when fewer than (r+1)² coefficient labels are active.
In particular, randomization of compatible pure states suffices for
up to three active labels and fails from four onwards.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density_rank_le positive_factor_iff)
open scoped Matrix ComplexOrder
variable {h : ℕ}

def boundedMixed (w : Label h → ℂ) (r : ℕ) : Set (Matrix (State h) (State h) ℂ) :=
  {M | M ∈ mixed w ∧ M.rank ≤ r}

theorem rank_one_solutions (w : Label h → ℂ) : boundedMixed w 1 = pureSet w := by
  ext M
  constructor
  · rintro ⟨m,k⟩
    obtain ⟨A,a,rfl⟩ := (embed_onto _).surjOn m
    rw [embed_rank] at k
    obtain ⟨F,e⟩ := positive_factor_iff.mp ⟨a.1,k⟩
    rw [rank_one F] at e
    refine pure_iff.mpr ⟨ket F 0,?_,congrArg (embed h) e⟩
    intro s
    have y := a.2 s
    rw [e,ray_entry,← Complex.normSq_eq_conj_mul_self,diag_entry,Complex.ofReal_inj] at y
    exact y
  · intro p
    refine ⟨pure_in_mixed p,?_⟩
    obtain ⟨f,_,_,rfl⟩ := p
    exact density_rank_le _

theorem generation (w : Label h → ℂ) (r : ℕ) :
    convexHull ℝ (boundedMixed w r) = mixed w ↔ count w < (r+1)^2 := by
  constructor
  · intro e
    by_contra! a
    obtain ⟨M,t,d⟩ := extreme_exists (Nat.succ_pos r) a
    rw [← e] at t
    have s := (show M ∈ boundedMixed w r from extremePoints_convexHull_subset t).2
    omega
  intro b
  apply Set.Subset.antisymm (convexHull_min (fun _ m => m.1) (mixed_convex w))
  conv_lhs => rw [← extreme_hull w]
  apply convexHull_mono
  intro M t
  refine ⟨t.1,?_⟩
  by_contra! k
  exact not_le.mpr b ((Nat.pow_le_pow_left k 2).trans (extreme_rank t))

theorem pure_hull (w : Label h → ℂ) :
    convexHull ℝ (pureSet w) = mixed w ↔ count w ≤ 3 := by
  rw [← rank_one_solutions,generation]
  omega

theorem uniform_generation (h r : ℕ) :
    convexHull ℝ (boundedMixed (flat h) r) = mixed (flat h) ↔ 2^h < (r+1)^2 := by
  rw [generation,count_flat]

theorem uniform_pure_hull (h : ℕ) :
    convexHull ℝ (pureSet (flat h)) = mixed (flat h) ↔ h ≤ 1 := by
  rw [pure_hull,count_flat]
  constructor
  · intro e
    by_contra! a
    have t := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ h by omega)
    omega
  intro a
  exact (Nat.pow_le_pow_right (by decide) a).trans (by decide)

assert_kernel_only generation
assert_kernel_only pure_hull
assert_kernel_only uniform_generation
assert_kernel_only uniform_pure_hull
end
end TetraStereo.Clar.Torus
