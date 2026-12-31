import TetraStereo.Engine.RingContactReplay
import TetraStereo.Engine.RingContactAffine

/-!
# When two readings recover every weight along a segment

A two-state mixture can be identified in the full library if all other
signal pairs lie strictly on the same side of its line. With a uniform
margin, the departure from this line bounds the mass on those other rows.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactEdge
open RingContactRange RingContactAffine
noncomputable section
variable {X : Type*}

/-- Read out the mixing fraction by calibrating at two reference states. -/
def readout (F : X → ℝ) (a b : X) (y : ℝ) := (y-F a)/(F b-F a)

theorem calibrated {F : X → ℝ} {a b : X} (ne : F a ≠ F b) (t : ℝ) :
    readout F a b (seg (F a) (F b) t) = t := by
  unfold readout seg
  rw [div_eq_iff (sub_ne_zero.mpr ne.symm)]
  ring

theorem linear (μ : Law X) (F : X → ℝ) (a b : X) :
    μ.mean (fun x => readout F a b (F x)) = readout F a b (μ.mean F) := by
  unfold Law.mean readout
  simp only [div_eq_mul_inv,← mul_assoc,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,μ.total,one_mul]

variable {F H : X → ℝ} {a b : X} {J : X → Bool} {δ : ℝ}

/-- A penalty can be bounded by the observed disagreement
if the proposed inequality holds on single structures. -/
theorem margin (μ : Law X) (cost : X → ℝ)
    (bound : ∀ x, δ*cost x ≤ readout F a b (F x) - readout H a b (H x)) :
    δ * μ.mean cost ≤ readout F a b (μ.mean F) - readout H a b (μ.mean H) := by
  rw [← linear μ F,← linear μ H]
  unfold Law.mean
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have e := mul_le_mul_of_nonneg_left (bound (μ.site i)) (μ.nonneg i)
  linarith only [e]

def Side (F H : X → ℝ) (a b : X) : Prop :=
  ∀ x, x ≠ a → x ≠ b → readout H a b (H x) < readout F a b (F x)

/-- A general exposed segment criterion. Equalities for every probe include
indicator functions, hence determine the whole finite probability law. -/
theorem recover (f : F a ≠ F b) (h : H a ≠ H b) (sa : J a = false) (sb : J b = true)
    (side : Side F H a b) (μ : Law X) (t : ℝ) :
    (μ.mean F = seg (F a) (F b) t ∧ μ.mean H = seg (H a) (H b) t) ↔
    ∀ g : X → ℝ, μ.mean g = seg (g a) (g b) t := by
  refine ⟨?_,fun all => ⟨all F,all H⟩⟩
  rintro ⟨ef,eh⟩
  let D := fun x => readout F a b (F x) - readout H a b (H x)
  have A : D a = 0 := by simp [D,readout]
  have B : D b = 0 := by
    simp [D,readout,sub_ne_zero.mpr f.symm,sub_ne_zero.mpr h.symm]
  have nn (x) : 0 ≤ D x := by
    by_cases e : x = a
    · exact (e ▸ A.ge : 0 ≤ D x)
    by_cases e' : x = b
    · exact (e' ▸ B.ge : 0 ≤ D x)
    exact sub_nonneg.mpr (side x e e').le
  have zero : μ.mean D = 0 := by
    have e : μ.mean D = readout F a b (μ.mean F) - readout H a b (μ.mean H) := by
      rw [← linear μ F,← linear μ H]
      simp only [Law.mean,D,mul_sub,Finset.sum_sub_distrib]
    rw [e,ef,eh,calibrated f,calibrated h,sub_self]
  have only (i) (p : 0 < μ.weight i) : μ.site i = a ∨ μ.site i = b := by
    by_contra! no
    have le : μ.weight i * D (μ.site i) ≤ μ.mean D :=
      Finset.single_le_sum (f := fun j => μ.weight j * D (μ.site j))
        (fun j _ => mul_nonneg (μ.nonneg j) (nn _)) (Finset.mem_univ i)
    exact (not_lt.mpr (le.trans zero.le)) (mul_pos p (sub_pos.mpr (side _ no.1 no.2)))
  have avg (g : X → ℝ) : μ.mean g = seg (g a) (g b) (μ.mean (bit J)) := by
    rw [← show ∑ i, μ.weight i * (if J (μ.site i) then g b else g a) =
      seg (g a) (g b) (μ.mean (bit J)) from weighted μ.site μ.weight J μ.total _ _]
    apply Finset.sum_congr rfl
    intro i _
    rcases (μ.nonneg i).eq_or_lt with z|pos
    · simp [← z]
    rcases only i pos with e|e <;> simp [e,sa,sb]
  have eq := congrArg (readout F a b) ((avg F).symm.trans ef)
  rw [calibrated f,calibrated f] at eq
  exact fun g => (avg g).trans (congrArg _ eq)

open RingContactReplay.Alkaloid
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def outside : Row → ℝ
  | .a | .d => 0
  | _ => 1

theorem side_K : Side L S .a .d := by
  intro x h g
  unfold readout L S
  norm_cast
  cases x
  · exact (h rfl).elim
  · decide +kernel
  · decide +kernel
  · exact (g rfl).elim
  · decide +kernel

theorem mass_bound (μ : Law Row) :
    (2/3) * μ.mean outside ≤ readout L .a .d (μ.mean L) - readout S .a .d (μ.mean S) := by
  apply margin
  intro x
  rw [show (2/3 : ℝ) = ↑(2/3 : ℚ) by norm_num]
  cases x <;> simp only [outside,readout,L,S,mul_zero,mul_one] <;>
    norm_cast <;> decide +kernel

def fromK (F : Row → ℝ) (t : ℝ) := seg (F .a) (F .d) t

/-- Both readings together force all five weights, even allowing arbitrary
alternative distributions over all five structures. -/
theorem both (μ : Law Row) (t : ℝ) :
    (μ.mean L = fromK L t ∧ μ.mean S = fromK S t) ↔
    ∀ g : Row → ℝ, μ.mean g = fromK g t := by
  have f : L .a < L .d := by unfold L; norm_cast; decide +kernel
  have h : S .a < S .d := by unfold S; norm_cast; decide +kernel
  exact recover (J := alt) f.ne h.ne (by decide +kernel) (by decide +kernel) side_K μ t

theorem generated {t : ℝ} (u : unit t) :
    ∃ μ : Law Row, μ.mean L = fromK L t ∧ μ.mean S = fromK S t :=
  ⟨pairLaw .a .d t u.1 u.2,mean_pair ..,mean_pair ..⟩

/-- Each separate moment has a different alternate explanation, one below
and the other above the true alternate-ring fraction at every interior t. -/
theorem separately {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    19/25*t < t ∧ possible alt L (19/25*t) (fromK L t) ∧
    t < 1 ∧ possible alt S 1 (fromK S t) := by
  have u : unit t := ⟨ht.le,hu.le⟩
  have l := (exact_iff extremaL).mp long_compatible
  have c : L .a ≤ L .c := r.ok0
  have e : S .e ≤ S .a ∧ S .a ≤ S .d := by unfold S; norm_cast; decide +kernel
  refine ⟨by linarith,(exact_iff extremaL).mpr ⟨by unfold unit; constructor <;> linarith,?_,?_⟩,
    hu,(exact_iff extremaS).mpr ⟨⟨zero_le_one,le_rfl⟩,?_,?_⟩⟩
  · change (1-19/25*t)*L .a + 19/25*t*L .d ≤ (1-t)*L .a+t*L .d
    have f : L .a ≤ L .d := by unfold L; norm_cast; decide +kernel
    linarith only [mul_le_mul_of_nonneg_left f ht.le]
  · change (1-t)*L .a+t*L .d ≤ (1-19/25*t)*L .c + 19/25*t*L .e
    have k : L .d ≤ (1-19/25)*L .c + 19/25*L .e := l.2.2
    linarith only [mul_le_mul_of_nonneg_left c (sub_nonneg.mpr hu.le),
      mul_le_mul_of_nonneg_left k ht.le]
  · change (1-1)*S .b+1*S .e ≤ (1-t)*S .a+t*S .d
    linarith only [e,mul_le_mul_of_nonneg_left e.2 ht.le]
  · change (1-t)*S .a+t*S .d ≤ (1-1)*S .a+1*S .d
    linarith only [mul_le_mul_of_nonneg_left e.2 (sub_nonneg.mpr u.2)]

/-- On every sample in the five-row model, the two calibrated readouts
give opposing bounds on the alternate-ring population. -/
theorem sandwich (μ : Law Row) :
    readout S .a .d (μ.mean S) ≤ μ.mean (bit alt) ∧
    μ.mean (bit alt) ≤ readout L .a .d (μ.mean L) := by
  have base (x : Row) :
      readout S .a .d (S x) ≤ bit alt x ∧ bit alt x ≤ readout L .a .d (L x) := by
    unfold readout L S bit
    cases x <;> split <;> rename_i e <;> first | (norm_cast; decide +kernel) |
      (exfalso; revert e; decide +kernel)
  rw [← linear μ S,← linear μ L]
  exact ⟨Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (base _).1 (μ.nonneg i)),Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (base _).2 (μ.nonneg i))⟩

/-- Error allowances are expressed as fractions of each K1 to K2 contrast.
Only the indicated sides of the two bands matter for these bounds. -/
theorem stable (μ : Law Row) {t u v : ℝ}
    (lo : t-v ≤ readout S .a .d (μ.mean S)) (hi : readout L .a .d (μ.mean L) ≤ t+u) :
    (t-v ≤ μ.mean (bit alt) ∧ μ.mean (bit alt) ≤ t+u) ∧ μ.mean outside ≤ 3/2*(u+v) :=
  ⟨⟨lo.trans (sandwich μ).1,(sandwich μ).2.trans hi⟩,by linarith only [mass_bound μ,lo,hi]⟩

assert_kernel_only calibrated
assert_kernel_only linear
assert_kernel_only margin
assert_kernel_only recover
assert_kernel_only side_K
assert_kernel_only mass_bound
assert_kernel_only both
assert_kernel_only generated
assert_kernel_only separately
assert_kernel_only sandwich
assert_kernel_only stable
end
end TetraStereo.Engine.RingContactEdge
