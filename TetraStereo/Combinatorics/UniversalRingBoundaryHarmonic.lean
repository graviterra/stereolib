import TetraStereo.KernelOnly
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Linarith

/-!
# The ambient boundary of one cyclic harmonic

A complex amplitude has the standard dihedral action by multiplication
by an nth root of unity and conjugation. Two real observations separate
these orbits. Their realizable region has an ambient frontier, with
equality precisely for amplitudes fixed by a reflection. This is a
single harmonic, with unrestricted complex amplitude.
-/
noncomputable section
namespace TetraStereo.Combinatorics.RingBoundary.Harmonic

def measure (n : ℕ) (z : ℂ) : ℝ × ℝ := (‖z‖^2, (z^n).re)

theorem identity (n : ℕ) (z : ℂ) :
    (measure n z).1^n = (measure n z).2^2 + (z^n).im^2 := by
  change (‖z‖^2)^n = (z^n).re^2 + (z^n).im^2
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← norm_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [sq]

variable {n : ℕ}

theorem range_iff (hn : 0 < n) (p : ℝ × ℝ) :
    p ∈ Set.range (measure n) ↔ 0 ≤ p.1 ∧ p.2^2 ≤ p.1^n := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨sq_nonneg _, by rw [identity]; exact le_add_of_nonneg_right (sq_nonneg _)⟩
  · rintro ⟨hp, hc⟩
    let w : ℂ := ⟨p.2,Real.sqrt (p.1^n - p.2^2)⟩
    let z := w ^ ((n:ℂ)⁻¹)
    have hw : z^n = w := Complex.cpow_nat_inv_pow w hn.ne'
    have hz := identity n z
    change (‖z‖^2)^n = (z^n).re^2 + (z^n).im^2 at hz
    rw [hw] at hz
    change (‖z‖^2)^n = p.2^2 + Real.sqrt (p.1^n - p.2^2)^2 at hz
    rw [Real.sq_sqrt (sub_nonneg.mpr hc), add_sub_cancel] at hz
    refine ⟨z,Prod.ext ((pow_left_inj₀ (sq_nonneg _) hp hn.ne').mp hz) ?_⟩
    change (z^n).re = p.2
    rw [hw]

theorem closed (hn : 0 < n) : IsClosed (Set.range (measure n)) := by
  rw [show Set.range (measure n) = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2^2 ≤ p.1^n} from
    Set.ext (range_iff hn)]
  exact (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le (continuous_snd.pow 2) (continuous_fst.pow n))

theorem interior_iff (hn : 0 < n) (p : ℝ × ℝ) :
    p ∈ interior (Set.range (measure n)) ↔ 0 < p.1 ∧ p.2^2 < p.1^n := by
  constructor
  · intro h
    have nonneg := ((range_iff hn p).mp (interior_subset h)).1
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    have ht : 0 < r/2 := half_pos hr
    have ha : (p.1,p.2+r/2) ∈ Metric.ball p r := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simp only [dist_self, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht]
      constructor <;> linarith
    have hd : (p.1,p.2-r/2) ∈ Metric.ball p r := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simp only [dist_self, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht]
      constructor <;> linarith
    have up : (p.2+r/2)^2 ≤ p.1^n := ((range_iff hn _).mp (hb ha)).2
    have dn : (p.2-r/2)^2 ≤ p.1^n := ((range_iff hn _).mp (hb hd)).2
    have lt : p.2^2 < p.1^n := by linarith only [up,dn,sq_pos_of_pos hr]
    refine ⟨lt_of_le_of_ne nonneg ?_,lt⟩
    intro hz
    rw [← hz, zero_pow hn.ne'] at lt
    exact (sq_nonneg _).not_gt lt
  · intro h
    have ho : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ q.2^2 < q.1^n} :=
      (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt (continuous_snd.pow 2) (continuous_fst.pow n))
    exact interior_maximal (fun q hq => (range_iff hn q).mpr ⟨hq.1.le,hq.2.le⟩) ho h

theorem frontier_iff (hn : 0 < n) (p : ℝ × ℝ) :
    p ∈ frontier (Set.range (measure n)) ↔ 0 ≤ p.1 ∧ p.2^2 = p.1^n := by
  rw [frontier, (closed hn).closure_eq, Set.mem_diff, range_iff hn, interior_iff hn]
  constructor
  · rintro ⟨⟨hm,hc⟩,h⟩
    refine ⟨hm, hc.eq_or_lt.resolve_right fun lt => h ⟨lt_of_le_of_ne hm ?_,lt⟩⟩
    intro hz
    rw [← hz, zero_pow hn.ne'] at lt
    exact (sq_nonneg _).not_gt lt
  · rintro ⟨hm,hc⟩
    exact ⟨⟨hm,hc.le⟩,fun h => hc.not_lt h.2⟩

theorem pow_iff (hn : 0 < n) (w z : ℂ) :
    w^n = z^n ↔ ∃ η : ℂ, η^n = 1 ∧ η*z = w := by
  constructor
  · intro h
    by_cases hz : z = 0
    · rw [hz,zero_pow hn.ne'] at h
      exact ⟨1, one_pow _, by rw [one_mul,hz,eq_zero_of_pow_eq_zero h]⟩
    exact ⟨w/z, by rw [div_pow,h,div_self (pow_ne_zero _ hz)],div_mul_cancel₀ _ hz⟩
  · rintro ⟨η,hη,rfl⟩
    rw [mul_pow,hη,one_mul]

theorem boundary_iff (hn : 0 < n) (z : ℂ) :
    measure n z ∈ frontier (Set.range (measure n)) ↔
      ∃ η : ℂ, η^n = 1 ∧ η * (star z) = z := by
  rw [frontier_iff hn, identity, ← pow_iff hn, ← star_pow, Complex.star_def, eq_comm (a := z^n),
    Complex.conj_eq_iff_im]
  simp only [measure,sq_nonneg,true_and]
  constructor
  · intro h
    exact sq_eq_zero_iff.mp (by linarith only [h])
  · intro h
    simp [h]

theorem boundary_indexed (hn : 0 < n) {ω : ℂ} (hω : IsPrimitiveRoot ω n) (z : ℂ) :
    measure n z ∈ frontier (Set.range (measure n)) ↔
      ∃ k : Fin n, ω^k.val * (star z) = z := by
  haveI : NeZero n := ⟨hn.ne'⟩
  rw [boundary_iff hn]
  constructor
  · rintro ⟨η,hη,e⟩
    obtain ⟨k,hk,rfl⟩ := hω.eq_pow_of_pow_eq_one hη
    exact ⟨⟨k,hk⟩,e⟩
  · rintro ⟨k,e⟩
    exact ⟨ω^k.val, by rw [← pow_mul,Nat.mul_comm,pow_mul,hω.pow_eq_one,one_pow],e⟩

assert_kernel_only identity
assert_kernel_only range_iff
assert_kernel_only closed
assert_kernel_only interior_iff
assert_kernel_only frontier_iff
assert_kernel_only pow_iff
assert_kernel_only boundary_iff
assert_kernel_only boundary_indexed

end TetraStereo.Combinatorics.RingBoundary.Harmonic

