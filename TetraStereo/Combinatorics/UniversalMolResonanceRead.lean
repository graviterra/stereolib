import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-!
# Coherent readings and classical mixtures of two fixed contributors

The overlap and the three real matrix elements for each observable are
external inputs. The Lewis placement count supplies none of these numbers.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance

/-- Diagonal, off-diagonal and diagonal entries, in that order. -/
structure Probe (K : Type) where
  a : K
  b : K
  d : K

def Probe.delta {K : Type} [Sub K] (q : Probe K) : K := q.a - q.d

def Probe.residual {K : Type} [Sub K] [Mul K] (q : Probe K) (s : K) : K := q.b - s*q.d

noncomputable section

def mass (s x y : ℝ) := x^2 + 2*s*x*y + y^2

def read (s : ℝ) (q : Probe ℝ) (x y : ℝ) :=
  (q.a*x^2 + 2*q.b*x*y + q.d*y^2) / mass s x y

def mix (q : Probe ℝ) (p : ℝ) := p*q.a + (1-p)*q.d

variable {s x y : ℝ} {ι : Type*}

/-- Expansion for two normalized vectors in a real inner-product space.
Only symmetry of the cross elements on the given pair is needed. -/
theorem expansion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hsym : inner ℝ v (T u) = inner ℝ u (T v)) (x y : ℝ) :
    let w := x • u + y • v
    inner ℝ w (T w) / ‖w‖^2 =
      read (inner ℝ u v) ⟨inner ℝ u (T u), inner ℝ u (T v), inner ℝ v (T v)⟩ x y := by
  dsimp only [read, mass]
  rw [← real_inner_self_eq_norm_sq]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hsym, real_inner_self_eq_norm_sq, norm_smul, hu, hv, mul_one,
    Real.norm_eq_abs, sq_abs, real_inner_comm v u]
  ring

theorem mass_pos (hs : |s| < 1) (h : x ≠ 0 ∨ y ≠ 0) : 0 < mass s x y := by
  by_cases hy : y = 0
  · simpa [mass, hy] using sq_pos_of_ne_zero (h.resolve_right (not_not.mpr hy))
  have b := abs_lt.mp hs
  have k : 0 < 1-s^2 := by nlinarith [b.1,b.2]
  unfold mass
  nlinarith only [sq_nonneg (x+s*y), mul_pos k (sq_pos_of_ne_zero hy)]

/-- A convex mixture always lies in the interval of endpoint readings. -/
theorem mix_mem (q : Probe ℝ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    min q.a q.d ≤ mix q p ∧ mix q p ≤ max q.a q.d := by
  have hc := sub_nonneg.mpr hp'
  unfold mix
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (min_le_left q.a q.d) hp,
      mul_le_mul_of_nonneg_left (min_le_right q.a q.d) hc]
  linarith only [mul_le_mul_of_nonneg_left (le_max_left q.a q.d) hp,
    mul_le_mul_of_nonneg_left (le_max_right q.a q.d) hc]

private theorem endpoint (hs : |s| < 1) (q : Probe ℝ)
    (h : ∀ x y, x ≠ 0 ∨ y ≠ 0 →
      min q.a q.d ≤ read s q x y ∧ read s q x y ≤ max q.a q.d) : q.b = s*q.a := by
  by_contra hn
  have hr := sub_ne_zero.mpr hn
  rcases le_total q.a q.d with hd | hd
  · have hz : q.a-q.d-1 ≠ 0 ∨ q.b-s*q.a ≠ 0 := Or.inr hr
    have t := (h _ _ hz).1
    rw [min_eq_left hd, read, le_div_iff₀ (mass_pos hs hz), mass] at t
    have pos := mul_pos (show 0 < q.d-q.a+2 by linarith) (sq_pos_of_ne_zero hr)
    linarith only [t,pos]
  have hz : q.a-q.d+1 ≠ 0 ∨ q.b-s*q.a ≠ 0 := Or.inr hr
  have t := (h _ _ hz).2
  rw [max_eq_left hd, read, div_le_iff₀ (mass_pos hs hz), mass] at t
  have pos := mul_pos (show 0 < q.a-q.d+2 by linarith) (sq_pos_of_ne_zero hr)
  linarith only [t,pos]

/-- One shared mixing weight for the complete family. -/
def Matches (s : ℝ) (Q : ι → Probe ℝ) (x y : ℝ) :=
  ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ i, read s (Q i) x y = mix (Q i) p

private theorem match_of_flat (hs : |s| < 1) (Q : ι → Probe ℝ)
    (flat : ∀ i, (Q i).b = s*(Q i).a ∧ (Q i).b = s*(Q i).d)
    (h : x ≠ 0 ∨ y ≠ 0) : Matches s Q x y := by
  have pos := mass_pos hs h
  by_cases z : s = 0
  · subst s
    refine ⟨x^2 / mass 0 x y, div_nonneg (sq_nonneg _) pos.le,
      (div_le_iff₀ pos).mpr ?_, fun i => ?_⟩
    · simp [mass, sq_nonneg y]
    rw [read, mix, (flat i).1]
    field_simp
    unfold mass
    ring
  refine ⟨0, le_rfl, zero_le_one, fun i => ?_⟩
  have eq := mul_left_cancel₀ z ((flat i).1.symm.trans (flat i).2)
  rw [read, div_eq_iff pos.ne', mix, eq, (flat i).2, mass]
  ring

/-- Exact single-probe criterion. Both overlap-corrected endpoints matter. -/
theorem interval_iff (hs : |s| < 1) (q : Probe ℝ) :
    (∀ x y, x ≠ 0 ∨ y ≠ 0 →
      min q.a q.d ≤ read s q x y ∧ read s q x y ≤ max q.a q.d) ↔
      q.b = s*q.a ∧ q.b = s*q.d := by
  constructor
  · intro h
    refine ⟨endpoint hs q h,endpoint hs ⟨q.d,q.b,q.a⟩ ?_⟩
    intro x y ht
    have e : read s ⟨q.d,q.b,q.a⟩ x y = read s q y x := by
      unfold read mass
      ring
    dsimp only
    rw [e, min_comm, max_comm]
    exact h y x ht.symm
  intro flat x y ht
  obtain ⟨p,hp,hp',eq⟩ := match_of_flat hs (fun _ : Unit => q) (fun _ => flat) ht
  rw [show read s q x y = mix q p from eq ()]
  exact mix_mem q hp hp'

/-- Every real direction admits a common mixture iff each individual
observable stays inside its own endpoint interval for every direction. -/
theorem all_match_iff (hs : |s| < 1) (Q : ι → Probe ℝ) :
    (∀ x y, x ≠ 0 ∨ y ≠ 0 → Matches s Q x y) ↔
      ∀ i, (Q i).b = s*(Q i).a ∧ (Q i).b = s*(Q i).d := by
  refine ⟨?_,fun flat _ _ => match_of_flat hs Q flat⟩
  intro h i
  apply (interval_iff hs (Q i)).mp
  intro x y ht
  obtain ⟨p,hp,hp',eq⟩ := h x y ht
  rw [eq i]
  exact mix_mem _ hp hp'

assert_kernel_only expansion
assert_kernel_only mass_pos
assert_kernel_only interval_iff
assert_kernel_only all_match_iff

end

end TetraStereo.Combinatorics.UniversalStereo.Resonance
