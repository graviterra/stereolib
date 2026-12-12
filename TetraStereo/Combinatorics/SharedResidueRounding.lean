import Mathlib.Data.Int.ModEq
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import TetraStereo.KernelOnly

/-! # One phase for rounding all residue-constrained heights

A real feasible potential is rounded to a prescribed integer residue at each
vertex. If an edge's integer upper bound has the prescribed endpoint difference
as its residue, the same phase preserves that inequality. This is simultaneous
over arbitrary edge and vertex types, including infinite types and parallel
edges. A lower bound is an upper bound on the reversed edge.
-/

namespace TetraStereo.Combinatorics.SharedResidueRounding

/-- The integer height obtained at one vertex with residue representative
`a`, given modulus `q` and a phase shared by all vertices. -/
noncomputable def height (q a : ℤ) (t θ : ℝ) : ℤ :=
  a + q * ⌊(t - a) / q + θ⌋

/-- Every phase selects a member of the prescribed residue class. -/
theorem height_modEq (q a : ℤ) (t θ : ℝ) : height q a t θ ≡ a [ZMOD q] := by
  apply Int.ModEq.symm
  exact Int.modEq_iff_dvd.mpr ⟨⌊(t - a) / q + θ⌋, by simp [height]⟩

/-- Translation by a whole rescaled lattice step commutes with floor.
In particular an integer difference bound survives a common phase shift. -/
theorem floor_phase_difference_le {x y : ℝ} {k : ℤ} (bound : y ≤ x + k) (θ : ℝ) :
    ⌊y + θ⌋ - ⌊x + θ⌋ ≤ k := by
  have shifted : y + θ ≤ (x + θ) + k := by linarith
  have h := Int.floor_le_floor shifted
  rw [Int.floor_add_intCast] at h
  omega

/-- A single directed upper difference bound is preserved for every common
phase when its value has the required residue. -/
theorem height_difference_le {q a b U : ℤ} (hq : 0 < q) {x y : ℝ}
    (feasible : y - x ≤ U) (compatible : U ≡ b - a [ZMOD q]) (θ : ℝ) :
    height q b y θ - height q a x θ ≤ U := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp compatible.symm
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hkR : (U : ℝ) - ((b : ℝ) - a) = (q : ℝ) * k := by exact_mod_cast hk
  have scaled : (y - b) / q ≤ (x - a) / q + k := by
    apply (div_le_iff₀ hqR).mpr
    rw [add_mul, div_mul_cancel₀ _ hqR.ne']
    linarith
  have h := floor_phase_difference_le scaled θ
  have hm := mul_le_mul_of_nonneg_left h hq.le
  rw [mul_sub] at hm
  unfold height
  omega

/-- One function of vertices respects every edge and every residue,
simultaneously. The phase is arbitrary and independent of the graph size. -/
theorem shared_height_feasible {V E : Type*} (src dst : E → V) (upper : E → ℤ)
    (q : ℤ) (hq : 0 < q) (a : V → ℤ) (t : V → ℝ)
    (feasible : ∀ e, t (dst e) - t (src e) ≤ upper e)
    (compatible : ∀ e, upper e ≡ a (dst e) - a (src e) [ZMOD q]) (θ : ℝ) :
    (∀ v, height q (a v) (t v) θ ≡ a v [ZMOD q]) ∧
    ∀ e, height q (a (dst e)) (t (dst e)) θ - height q (a (src e)) (t (src e)) θ ≤ upper e := by
  exact ⟨fun v => height_modEq _ _ _ _,
    fun e => height_difference_le hq (feasible e) (compatible e) θ⟩

/-- Under the residue compatibility condition, real feasibility is equivalent
to integer feasibility with all the prescribed vertex residues. -/
theorem exists_real_iff_exists_residue_height {V E : Type*} (src dst : E → V)
    (upper : E → ℤ) (q : ℤ) (hq : 0 < q) (a : V → ℤ)
    (compatible : ∀ e, upper e ≡ a (dst e) - a (src e) [ZMOD q]) :
    (∃ t : V → ℝ, ∀ e, t (dst e) - t (src e) ≤ upper e) ↔
      ∃ h : V → ℤ, (∀ v, h v ≡ a v [ZMOD q]) ∧ ∀ e, h (dst e) - h (src e) ≤ upper e := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨_, shared_height_feasible src dst upper q hq a t ht compatible 0⟩
  · rintro ⟨h, _, hh⟩
    refine ⟨fun v => (h v : ℝ), fun e => ?_⟩
    change (h (dst e) : ℝ) - (h (src e) : ℝ) ≤ (upper e : ℝ)
    exact_mod_cast hh e

/-- On the unit phase interval, the upward outcome occurs on the terminal
interval of length `Int.fract x`, including its left endpoint. -/
theorem floor_phase_threshold (x θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ⌊x + θ⌋ = if θ < 1 - Int.fract x then ⌊x⌋ else ⌊x⌋ + 1 := by
  have lo := Int.fract_nonneg x
  have hi := Int.fract_lt_one x
  by_cases h : θ < 1 - Int.fract x
  · rw [if_pos h, Int.floor_eq_iff]
    unfold Int.fract at lo h
    constructor <;> linarith
  · rw [if_neg h, Int.floor_eq_iff, Int.cast_add, Int.cast_one]
    unfold Int.fract at hi h
    constructor <;> linarith

/-- On one period, the rounded height takes the adjacent residue values
`low` and `low + q`; the phase threshold is explicit. -/
theorem height_phase_threshold (q a : ℤ) (t θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) :
    let x := (t - a) / q
    let low := a + q * ⌊x⌋
    height q a t θ = if θ < 1 - Int.fract x then low else low + q := by
  dsimp only
  rw [height, floor_phase_threshold _ _ h0 h1]
  split <;> simp_all [mul_add, add_assoc]

/-- The two outcome intervals from `floor_phase_threshold` have lengths
`1 - fract x` and `fract x`. Weighting the two integer heights by these
lengths recovers the original real height exactly. -/
theorem height_phase_mean {q : ℤ} (hq : 0 < q) (a : ℤ) (t : ℝ) :
    let x := (t - a) / q
    let low := a + q * ⌊x⌋
    (1 - Int.fract x) * (low : ℝ) + Int.fract x * ((low + q : ℤ) : ℝ) = t := by
  dsimp only
  set x := (t - a) / q with hx
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have scale : x * q = t - a := hx ▸ div_mul_cancel₀ _ hqR.ne'
  push_cast
  unfold Int.fract
  nlinarith only [scale]

assert_kernel_only TetraStereo.Combinatorics.SharedResidueRounding.height_modEq
assert_kernel_only TetraStereo.Combinatorics.SharedResidueRounding.floor_phase_difference_le
assert_kernel_only TetraStereo.Combinatorics.SharedResidueRounding.height_difference_le
assert_kernel_only TetraStereo.Combinatorics.SharedResidueRounding.shared_height_feasible
assert_kernel_only TetraStereo.Combinatorics.SharedResidueRounding.exists_real_iff_exists_residue_height
assert_kernel_only TetraStereo.Combinatorics.SharedResidueRounding.floor_phase_threshold
assert_kernel_only TetraStereo.Combinatorics.SharedResidueRounding.height_phase_threshold
assert_kernel_only TetraStereo.Combinatorics.SharedResidueRounding.height_phase_mean

end TetraStereo.Combinatorics.SharedResidueRounding
