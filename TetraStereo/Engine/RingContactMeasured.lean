import TetraStereo.Engine.RingContactExample
import TetraStereo.Engine.RingContactSimplex

/-!
# Reported strychnine centers in the five-row model

Sternberg and Witter, doi:10.3390/molecules27227987, supplementary Table S3,
Experiment column (Kolmer et al.). L = H23b–H11b at 3.596 Å, S = H11b–H11a
at 1.795 Å, R = H22–H23b at 2.37 Å. The printed decimals are taken as
exact inputs for this model check. Table S3 gives separate error estimates.
The comparison uses calibrated moments, not two observables inferred from
one ratio. Assignment and the physical forward model are external inputs.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactMeasured
open RingContactReplay.Alkaloid RingProtonSignal RingContactLaw RingContactRange
open RingContactExample RingContactAffine RingContactSimplex
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def l0 : ℝ := ↑(rate (3596000^2))
def s0 : ℝ := ↑(rate (1795000^2))
def r0 : ℝ := ↑(rate (2370000^2))

theorem short_center (μ : Law Row) : s0 < μ.mean S := by
  have lo : s0 < S .e := by unfold s0 S; norm_cast; decide +kernel
  have all (x) : S .e ≤ S x := by
    unfold S
    norm_cast
    cases x <;> decide +kernel
  have le : (∑ i, μ.weight i * S .e) ≤ μ.mean S :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (all _) (μ.nonneg i)
  rw [← Finset.sum_mul,μ.total,one_mul] at le
  exact lo.trans_le le

theorem old_infeasible : ¬ ∃ μ : Law Row, μ.mean L = l0 ∧ μ.mean S = s0 := by
  rintro ⟨μ,_,e⟩
  exact (short_center μ).ne' e

/-- Barycentric numerators at the reported (L,R) pair. -/
def area (x y : Row) := (L y-L x)*(r0-R x) - (R y-R x)*(l0-L x)

def mass (i j k : Row) := area j k / det L R i j k

def fitsTriangle (i j k : Row) : Prop :=
  (0 < mass i j k ∧ 0 < mass j k i ∧ 0 < mass k i j ∧
    mass i j k + mass j k i + mass k i j = 1) ∧
  mass i j k*L i + mass j k i*L j + mass k i j*L k = l0 ∧
  mass i j k*R i + mass j k i*R j + mass k i j*R k = r0

theorem first_fit : fitsTriangle .a .c .d := by
  unfold fitsTriangle mass area det l0 r0 L R
  norm_cast
  decide +kernel

theorem second_fit : fitsTriangle .b .c .e := by
  unfold fitsTriangle mass area det l0 r0 L R
  norm_cast
  decide +kernel

def law {i j k : Row} (h : fitsTriangle i j k) : Law Row where
  size := 3
  site := fun n => if n = 0 then i else if n = 1 then j else k
  weight := fun n => if n = 0 then mass i j k else if n = 1 then mass j k i else mass k i j
  nonneg := by
    intro n
    split
    · exact h.1.1.le
    split
    · exact h.1.2.1.le
    · exact h.1.2.2.1.le
  total := by simpa [Fin.sum_univ_three] using h.1.2.2.2

def hits (μ : Law Row) : Prop := μ.mean L = l0 ∧ μ.mean R = r0

theorem hit {i j k : Row} (h : fitsTriangle i j k) : hits (law h) := by
  simpa [hits,law,Law.mean,Fin.sum_univ_three] using h.2

def A := law first_fit
def B := law second_fit
def population (μ : Law Row) := μ.mean (bit alt)

theorem populations : population A = mass .d .a .c ∧ population B = mass .e .b .c := by
  have a : alt .a = false := by decide +kernel
  have b : alt .b = false := by decide +kernel
  have c : alt .c = false := by decide +kernel
  have d : alt .d = true := by decide +kernel
  have e : alt .e = true := by decide +kernel
  simp [population,A,B,law,Law.mean,Fin.sum_univ_three,bit,a,b,c,d,e]

theorem different : population B < 1/50 ∧ 1/40 < population A := by
  rw [populations.1,populations.2,show (1/50:ℝ) = ↑(1/50:ℚ) by norm_num,
    show (1/40:ℝ) = ↑(1/40:ℚ) by norm_num]
  unfold mass area det l0 r0 L R
  norm_cast
  decide +kernel

theorem new_ambiguous : hits A ∧ hits B ∧ population B < population A ∧
    ¬ UniqueAt L R l0 r0 := by
  have ha : hits A := hit first_fit
  have hb : hits B := hit second_fit
  have lt : population B < population A := by linarith only [different]
  refine ⟨ha,hb,lt,?_⟩
  rintro ⟨μ,_,_,same⟩
  exact lt.ne ((same B hb.1 hb.2 (bit alt)).trans (same A ha.1 ha.2 (bit alt)).symm)

/-- The coefficient of the third vertex in the signed barycentric
coordinates of a single structure or of an ensemble mean. -/
def coefficient (x y z i : Row) := det L R x y i / det L R z x y

theorem coefficient_mean {μ : Law Row} (h : hits μ) (x y z : Row) :
    μ.mean (coefficient x y z) = mass z x y := by
  have e : μ.mean (coefficient x y z) = μ.mean (det L R x y) / det L R z x y := by
    simp only [Law.mean,coefficient,div_eq_mul_inv,← mul_assoc,← Finset.sum_mul]
  rw [e,RingContactLine.mean_det,h.1,h.2]
  rfl

/-- A lower and an upper affine bound on the ring-F indicator,
tight on precisely the two reported triples. -/
theorem bracket_row (x : Row) :
    coefficient .b .c .e x ≤ bit alt x ∧ bit alt x ≤ coefficient .a .c .d x := by
  unfold coefficient det L R bit
  cases x <;> split <;> rename_i e <;> first | (norm_cast; decide +kernel) |
    (exfalso; revert e; decide +kernel)

theorem bracket {μ : Law Row} (h : hits μ) :
    population B ≤ population μ ∧ population μ ≤ population A := by
  rw [populations.1,populations.2,← coefficient_mean h .b .c .e,← coefficient_mean h .a .c .d]
  unfold population Law.mean
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bracket_row (μ.site i)).1 (μ.nonneg i),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bracket_row (μ.site i)).2 (μ.nonneg i)⟩

private theorem segment {t : ℝ} (u : unit t) :
    ∃ ξ : Law Row, ∀ g : Row → ℝ, ξ.mean g = seg (B.mean g) (A.mean g) t := by
  let x : Fin (B.size+A.size) → Row := Fin.addCases B.site A.site
  let w : Fin (B.size+A.size) → ℝ :=
    Fin.addCases (fun i => (1-t)*B.weight i) (fun i => t*A.weight i)
  have nn (i) : 0 ≤ w i := by
    refine Fin.addCases (motive := fun i => 0 ≤ w i) (fun k => ?_) (fun k => ?_) i
    · simpa [w] using mul_nonneg (sub_nonneg.mpr u.2) (B.nonneg k)
    · simpa [w] using mul_nonneg u.1 (A.nonneg k)
  have total : ∑ i, w i = 1 := by
    simp [w,Fin.sum_univ_add,← Finset.mul_sum,B.total,A.total]
  refine ⟨⟨_,x,w,nn,total⟩,fun g => ?_⟩
  simp [Law.mean,x,w,Fin.sum_univ_add,mul_assoc,← Finset.mul_sum,seg]

/-- Sharp identified interval for the alternate ring-F mass at the printed
centers L and R, with every intermediate value achievable. -/
theorem sharp (p : ℝ) :
    (∃ μ : Law Row, hits μ ∧ population μ = p) ↔ population B ≤ p ∧ p ≤ population A := by
  constructor
  · rintro ⟨μ,h,rfl⟩
    exact bracket h
  · rintro ⟨lo,hi⟩
    obtain ⟨t,u,e⟩ := interpolate lo hi
    obtain ⟨μ,m⟩ := segment u
    have ha : hits A := hit first_fit
    have hb : hits B := hit second_fit
    refine ⟨μ,⟨?_,?_⟩,(m (bit alt)).trans e⟩
    · rw [m,hb.1,ha.1]; unfold seg; ring
    · rw [m,hb.2,ha.2]; unfold seg; ring

theorem endpoint_values :
    1913247/100000000 < population B ∧ population B < 1913248/100000000 ∧
    2559402/100000000 < population A ∧ population A < 2559403/100000000 := by
  rw [populations.1,populations.2]
  suffices h : 1913247 < mass .e .b .c * 100000000 ∧ mass .e .b .c * 100000000 < 1913248 ∧
      2559402 < mass .d .a .c * 100000000 ∧ mass .d .a .c * 100000000 < 2559403 by
    simpa only [div_lt_iff₀ (by norm_num : (0:ℝ) < 100000000),
      lt_div_iff₀ (by norm_num : (0:ℝ) < 100000000)] using h
  unfold mass area det l0 r0 L R
  norm_cast
  decide +kernel

assert_kernel_only short_center
assert_kernel_only old_infeasible
assert_kernel_only first_fit
assert_kernel_only second_fit
assert_kernel_only hit
assert_kernel_only populations
assert_kernel_only different
assert_kernel_only new_ambiguous
assert_kernel_only coefficient_mean
assert_kernel_only bracket_row
assert_kernel_only bracket
assert_kernel_only sharp
assert_kernel_only endpoint_values

end
end TetraStereo.Engine.RingContactMeasured
