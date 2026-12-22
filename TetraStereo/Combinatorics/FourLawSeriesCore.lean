import TetraStereo.Combinatorics.FourLawSZShiftSym
import TetraStereo.Combinatorics.FourLawSZShiftTriples
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Coeff

/-! Characteristic-p series coefficients for pairs and triples.
For the third site use a polynomial indeterminate Y, at the second site
use -(1+Y), and at the first use 1. Only the first few Y coefficients
will be needed. -/
namespace TetraStereo.Four.Series
noncomputable section
open Finset PowerSeries
open scoped Polynomial
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K : Type} [Field K]

def Ban (n : ℕ) := n%12 ≠ 0 ∧ n%12 ≠ 2 ∧ n%12 ≠ 10

def OddBan (n : ℕ) := n%2=1 ∧ n%3 ≠ 0

def profile (a : K[X]) (f : PowerSeries K) : PowerSeries K[X] :=
  rescale a (PowerSeries.map Polynomial.C f)

def triple (f : PowerSeries K) : PowerSeries K[X] :=
  profile Polynomial.X f * (profile 1 f * profile (-(Polynomial.X+1)) f)

def core (f : PowerSeries K) (n q : ℕ) : K :=
  ∑ i ∈ range (n+1), coeff i f * coeff (n-i) f * (-1:K)^i * i.choose q

structure Clean (p : ℕ) (f : PowerSeries K) : Prop where
  unit : coeff 0 f = 1
  pair : ∀ n < p, Ban n → core f n 0 = 0
  full : ∀ n < p, OddBan n → coeff n (triple f) = 0

theorem core_coeff (f : PowerSeries K) (n q : ℕ) :
    (coeff n (profile 1 f * profile (-(Polynomial.X+1)) f)).coeff q = core f n q := by
  unfold core profile
  rw [mul_comm,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,Polynomial.finset_sum_coeff]
  refine sum_congr rfl fun i _ => ?_
  simp only [coeff_rescale,coeff_map,one_pow,one_mul]
  rw [show (-(Polynomial.X + 1) : K[X]) ^ i * Polynomial.C (coeff i f) *
      Polynomial.C (coeff (n-i) f) =
      Polynomial.C (coeff i f * coeff (n-i) f * (-1:K)^i) * (Polynomial.X+1)^i by
        rw [map_mul,map_mul,map_pow,map_neg,map_one,neg_pow]; ring]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_one_pow]

theorem triple_coeff (f : PowerSeries K) {n q : ℕ} (h : q ≤ n) :
    (coeff n (triple f)).coeff q =
      ∑ i ∈ range (q+1), coeff i f * core f (n-i) (q-i) := by
  unfold triple
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,Polynomial.finset_sum_coeff]
  symm
  refine sum_subset_zero_on_sdiff (range_mono (Nat.succ_le_succ h)) ?_ ?_
  · intro i hi
    rw [mem_sdiff,mem_range,mem_range] at hi
    simp only [profile,coeff_rescale,coeff_map,mul_assoc,Polynomial.coeff_X_pow_mul',
      if_neg (show ¬ i ≤ q by omega)]
  intro i hi
  rw [mem_range] at hi
  conv_rhs => lhs; lhs; rw [profile,coeff_rescale,coeff_map]
  rw [mul_assoc,Polynomial.coeff_X_pow_mul',if_pos (show i ≤ q by omega),
      Polynomial.coeff_C_mul,core_coeff]


theorem triple_zero (f : PowerSeries K) (n : ℕ) (h : coeff 0 f = 1) :
    (coeff n (triple f)).coeff 0 = core f n 0 := by
  rw [triple_coeff _ (Nat.zero_le _)]
  simp [h]

theorem Clean.one {f : PowerSeries K} {p n : ℕ} (h : Clean p f)
    (lt : n < p) (hn : OddBan n) :
    core f n 1 + coeff 1 f * core f (n-1) 0 = 0 := by
  have pos : 1 ≤ n := by unfold OddBan at hn; omega
  have t := triple_coeff f pos
  rw [h.full n lt hn,Polynomial.coeff_zero] at t
  simpa [sum_range_succ,h.unit] using t.symm

theorem Clean.three {f : PowerSeries K} {p n : ℕ} (h : Clean p f)
    (lt : n < p) (hn : OddBan n) (pos : 3 ≤ n) :
    core f n 3 + coeff 1 f * core f (n-1) 2 +
      coeff 2 f * core f (n-2) 1 + coeff 3 f * core f (n-3) 0 = 0 := by
  have t := triple_coeff f pos
  rw [h.full n lt hn,Polynomial.coeff_zero] at t
  simpa [sum_range_succ,h.unit] using t.symm

/-- Factor out all degrees divisible by twelve. -/
def Sparse {R : Type} [CommRing R] (g : PowerSeries R) :=
  ∀ n, n%12 ≠ 0 → coeff n g = 0

theorem sparse_mul {R : Type} [CommRing R] {f g : PowerSeries R} (a : Sparse f) (b : Sparse g) :
    Sparse (f*g) := by
  intro n hn
  rw [coeff_mul]
  refine sum_eq_zero fun ⟨i,j⟩ hij => ?_
  rw [mem_antidiagonal] at hij
  dsimp at hij ⊢
  by_cases h : i%12=0
  · rw [b j (by omega),mul_zero]
  rw [a i h,zero_mul]

theorem sparse_triple {f : PowerSeries K} (a : Sparse f) : Sparse (triple f) := by
  have s (b : K[X]) : Sparse (profile b f) := by
    intro n hn
    simp [profile,a n hn]
  exact sparse_mul (s _) (sparse_mul (s _) (s _))

theorem coeff_low {R : Type} [CommRing R] {f g : PowerSeries R} (hg : coeff 0 g = 1)
    (n : ℕ) (hm : ∀ i, 0 < i → i ≤ n → coeff i g ≠ 0 → coeff (n-i) f = 0) :
    coeff n (f*g) = coeff n f := by
  rw [mul_comm,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos n))]
  · simp [hg]
  intro i hi ne
  by_cases t : coeff i g = 0
  · simp [t]
  rw [hm i (Nat.pos_of_ne_zero ne) (Nat.le_of_lt_succ (mem_range.mp hi)) t,mul_zero]

theorem cancel_sparse {R : Type} [CommRing R] {f g : PowerSeries R}
    (hg : coeff 0 g = 1) (hs : Sparse g)
    (P : ℕ → Prop) (step : ∀ n i, i ≤ n → i%12 = 0 → P n → P (n-i))
    (h : ∀ n, P n → coeff n (f*g) = 0) : ∀ n, P n → coeff n f = 0 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [← coeff_low (f := f) hg n, h n hn]
    exact fun i pos hi ne => ih _ (by omega) (step _ _ hi (by by_contra t; exact ne (hs _ t)) hn)

theorem normalize {p : ℕ} {f : PowerSeries K} (h : Clean p f) :
    ∃ a g : PowerSeries K, Clean p a ∧ Sparse g ∧ f = a*g ∧
      (∀ n, 0 < n → n%12 = 0 → coeff n a = 0) ∧
      (∀ n < 12, coeff n a = coeff n f) := by
  let g := mk fun i => if i%12 = 0 then coeff i f else 0
  let a := f * g⁻¹
  have hg : coeff 0 g = 1 := by simp [g,h.unit]
  have hs : Sparse g := by intro i hi; simp [g,hi]
  have eq : a*g = f := by
    unfold a
    rw [mul_assoc,PowerSeries.inv_mul_cancel g, mul_one]
    rw [← coeff_zero_eq_constantCoeff_apply,hg]
    exact one_ne_zero
  have low (n : ℕ) (hn : n < 12) : coeff n a = coeff n f := by
    rw [← eq]
    exact (coeff_low hg _ fun i pos hi ne => (ne (hs i (by omega))).elim).symm
  have au : coeff 0 a = 1 := (low _ (by decide)).trans h.unit
  refine ⟨a,g,⟨au,?_,?_⟩,hs,eq.symm,?_,low⟩
  · have units (x : K[X]) : coeff 0 (profile x g) = 1 := by simp [profile,hg]
    have prod : coeff 0 (profile 1 g * profile (-(Polynomial.X+1)) g) = 1 := by
      rw [coeff_mul]; simp [units]
    have sp (x : K[X]) : Sparse (profile x g) := by
      intro n hn; simp [profile, hs n hn]
    intro n lt bn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have pair := h.pair n lt bn
      rw [← eq,← core_coeff] at pair
      have prod_eq (x : K[X]) : profile x (a*g) = profile x a * profile x g := by simp [profile]
      rw [prod_eq,prod_eq,mul_mul_mul_comm,coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk,Polynomial.finset_sum_coeff,
        sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self n))] at pair
      · simpa only [Nat.sub_self,prod,mul_one,core_coeff] using pair
      intro i hi ne
      rw [mem_range] at hi
      by_cases z : (n-i)%12 = 0
      · rw [Polynomial.mul_coeff_zero,core_coeff,ih i (by omega) (by omega) (by unfold Ban at *; omega),zero_mul]
      rw [sparse_mul (sp _) (sp _) _ z,mul_zero,Polynomial.coeff_zero]
  · have tg : coeff 0 (triple g) = 1 := by
      simp [triple,profile,coeff_mul,hg]
    have te : triple f = triple a * triple g := by
      rw [← eq]
      simp only [triple,profile,map_mul]
      ring
    intro n lt bn
    apply cancel_sparse tg (sparse_triple hs) (fun i => i<p ∧ OddBan i)
      (by intros; unfold OddBan at *; omega) _ n ⟨lt,bn⟩
    intro i hi
    rw [← te,h.full i hi.1 hi.2]
  · have z : ∀ n, n%12 = 0 → coeff n ((a-1)*g) = 0 := by
      intro n hn
      rw [sub_mul,one_mul,eq,map_sub]
      simp [g,hn]
    intro n pos hn
    have b := cancel_sparse hg hs (fun i => i%12=0) (by intros; omega) z n hn
    simpa [coeff_one,pos.ne'] using b

end
end TetraStereo.Four.Series
