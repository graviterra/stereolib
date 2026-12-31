import TetraStereo.Engine.RingContactScale

/-!
# Two independently normalized contact pairs

The first ratio supplies a linear constraint whose coefficients depend on
its value. Normalizing by the other denominator puts that constraint and
the second ratio into the ordinary planar test. As a result the supporting
line test can change even on one fixed positive support.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingContactRatioSwitch
open RingContactAffine RingContactLaw RingContactLine RingContactScale
noncomputable section
variable {X : Type*} {G D : X → ℝ}

/-- Each pair of means can have its own positive acquisition scale. -/
def Separate (F G H D : X → ℝ) (μ : Law X) : Prop :=
  ∀ ν : Law X, ν.mean F / ν.mean G = μ.mean F / μ.mean G →
    ν.mean H / ν.mean D = μ.mean H / μ.mean D → ∀ g, ν.mean g = μ.mean g

def cross (F G : X → ℝ) (μ : Law X) (x : X) :=
  μ.mean G * F x - μ.mean F * G x

theorem separate_iff (pg : ∀ x, 0 < G x) (pd : ∀ x, 0 < D x)
    (F H : X → ℝ) (μ : Law X) :
    Separate F G H D μ ↔ Determines (normalized (cross F G μ) D) (normalized H D) μ := by
  have av (ν : Law X) : ν.mean (cross F G μ) = μ.mean G * ν.mean F - μ.mean F * ν.mean G := by
    change ∑ i, ν.weight i * cross F G μ (ν.site i) = _
    simp only [cross, mul_sub, Finset.sum_sub_distrib,
      mul_left_comm (ν.weight _) (μ.mean G), mul_left_comm (ν.weight _) (μ.mean F),
      ← Finset.mul_sum]
    rfl
  have eq (ν : Law X) :
      ν.mean (cross F G μ) / ν.mean D = μ.mean (cross F G μ) / μ.mean D ↔
      ν.mean F / ν.mean G = μ.mean F / μ.mean G := by
    rw [av, av, mul_comm (μ.mean G) (μ.mean F), sub_self, zero_div,
      div_eq_zero_iff, or_iff_left (mean_pos pd ν).ne', sub_eq_zero,
      div_eq_div_iff (mean_pos pg ν).ne' (mean_pos pg μ).ne', mul_comm (μ.mean G)]
  rw [← two_ratios_iff pd]
  exact ⟨fun u ν f => u ν ((eq ν).mp f), fun u ν f => u ν ((eq ν).mpr f)⟩

assert_kernel_only separate_iff

/-- Determinant computed at the pure row i. -/
def margin (F G H D : X → ℝ) (a b i x : X) : ℝ :=
  det (fun z => (G i * F z - F i * G z) / D z) (normalized H D) a b x

theorem margin_pair (F G H D : X → ℝ) (a b x : X) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    det (normalized (cross F G (pairLaw a b t ht hu)) D) (normalized H D) a b x =
      (1-t) * margin F G H D a b a x + t * margin F G H D a b b x := by
  simp only [margin, det, normalized, cross, mean_pair, div_eq_mul_inv]
  ring

/-- Every outsider gives a strict linear inequality in the population.
The two consistent orientations need to be tested separately. -/
theorem edge_iff (pg : ∀ x, 0 < G x) (pd : ∀ x, 0 < D x)
    (F H : X → ℝ) {a b : X} (sep : normalized H D a ≠ normalized H D b)
    {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    Separate F G H D (pairLaw a b t ht.le hu.le) ↔
      (∀ x, x ≠ a → x ≠ b →
        0 < (1-t) * margin F G H D a b a x + t * margin F G H D a b b x) ∨
      (∀ x, x ≠ a → x ≠ b →
        (1-t) * margin F G H D a b a x + t * margin F G H D a b b x < 0) := by
  have p : Positive (pairLaw a b t ht.le hu.le) a := ⟨(0 : Fin 2),sub_pos.mpr hu,rfl⟩
  have q : Positive (pairLaw a b t ht.le hu.le) b := ⟨(1 : Fin 2),ht,rfl⟩
  have s : Supported (pairLaw a b t ht.le hu.le) (fun x => x = a ∨ x = b) := by
    rintro _ ⟨i,_,rfl⟩
    change (if i = (0 : Fin 2) then a else b) = a ∨ (if i = (0 : Fin 2) then a else b) = b
    split <;> simp
  rw [separate_iff pg pd, pair_iff p q (ne_of_apply_ne (normalized H D) sep) s]
  have u : Separated (normalized (cross F G (pairLaw a b t ht.le hu.le)) D) (normalized H D) a b :=
    Or.inr sep
  rw [and_iff_right u]
  simp only [OneSide, margin_pair]

assert_kernel_only margin_pair
assert_kernel_only edge_iff

open RingContactExample RingContactReplay.Alkaloid
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- H11(pro-R) to H23(pro-S), the other H23 assignment. -/
def other (x : Row) : ℝ := ↑(RingProtonSignal.signal (geom x) 29 40)

theorem other_pos (x : Row) : 0 < other x := by
  unfold other
  norm_cast
  cases x <;> decide +kernel

def m (j i x : Row) := margin L R S other j .d i x

theorem signs_a :
    normalized S other .d < normalized S other .a ∧
    m .a .a .b < 0 ∧ m .a .d .b < 0 ∧
    m .a .a .e < 0 ∧ m .a .d .e < 0 ∧
    m .a .a .c < 0 ∧ 0 < m .a .d .c := by
  simp only [m, margin, det, normalized, L, R, S, other]
  norm_cast
  decide +kernel

theorem signs_c :
    normalized S other .d < normalized S other .c ∧
    m .c .c .b < 0 ∧ m .c .d .b < 0 ∧
    m .c .c .e < 0 ∧ m .c .d .e < 0 ∧
    0 < m .c .c .a ∧ m .c .d .a < 0 := by
  simp only [m, margin, det, normalized, L, R, S, other]
  norm_cast
  decide +kernel

def cutoffA := -m .a .a .c / (m .a .d .c - m .a .a .c)
def cutoffC := m .c .c .a / (m .c .c .a - m .c .d .a)

theorem brackets :
    ↑(7039859 / 10000000 : ℚ) < cutoffA ∧ cutoffA < ↑(7039860 / 10000000 : ℚ) ∧
    ↑(6644573 / 10000000 : ℚ) < cutoffC ∧ cutoffC < ↑(6644574 / 10000000 : ℚ) := by
  simp only [cutoffA, cutoffC, m, margin, det, normalized, L, R, S, other]
  norm_cast
  decide +kernel

private theorem both_neg {t u v : ℝ} (ht : 0 < t) (hu : t < 1) (a : u < 0) (b : v < 0) :
    (1-t) * u + t * v < 0 :=
  add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hu) a) (mul_neg_of_pos_of_neg ht b)

/-- With the ratio pair L/R and S/other, positive K1–K2 mixtures are
identified exactly below cutoffA. Equality already loses uniqueness. -/
theorem k1_iff {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    Separate L R S other (pairLaw .a .d t ht.le hu.le) ↔ t < cutoffA := by
  obtain ⟨sep,b₀,b₁,e₀,e₁,c₀,c₁⟩ := signs_a
  have b := both_neg ht hu b₀ b₁
  have e := both_neg ht hu e₀ e₁
  have c : (1-t) * m .a .a .c + t * m .a .d .c < 0 ↔ t < cutoffA := by
    rw [cutoffA, lt_div_iff₀ (sub_pos.mpr (c₀.trans c₁))]
    constructor <;> intro h <;> linarith only [h]
  rw [edge_iff reference_pos other_pos L S sep.ne' ht hu, ← c]
  constructor
  · rintro (pos|neg)
    · exact (b.not_gt (pos .b (by intro h; cases h) (by intro h; cases h))).elim
    · exact neg .c (by intro h; cases h) (by intro h; cases h)
  · intro h
    right
    intro x ha hd
    cases x
    · exact (ha rfl).elim
    · exact b
    · exact h
    · exact (hd rfl).elim
    · exact e

/-- With the very same contact pairs, positive major–K2 mixtures are
identified exactly above cutoffC. The parameter is the K2 mass. -/
theorem major_iff {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    Separate L R S other (pairLaw .c .d t ht.le hu.le) ↔ cutoffC < t := by
  obtain ⟨sep,b₀,b₁,e₀,e₁,a₀,a₁⟩ := signs_c
  have b := both_neg ht hu b₀ b₁
  have e := both_neg ht hu e₀ e₁
  have a : (1-t) * m .c .c .a + t * m .c .d .a < 0 ↔ cutoffC < t := by
    rw [cutoffC, div_lt_iff₀ (sub_pos.mpr (a₁.trans a₀))]
    constructor <;> intro h <;> linarith only [h]
  rw [edge_iff reference_pos other_pos L S sep.ne' ht hu, ← a]
  constructor
  · rintro (pos|neg)
    · exact (b.not_gt (pos .b (by intro h; cases h) (by intro h; cases h))).elim
    · exact neg .a (by intro h; cases h) (by intro h; cases h)
  · intro h
    right
    intro x hc hd
    cases x
    · exact h
    · exact b
    · exact (hc rfl).elim
    · exact (hd rfl).elim
    · exact e

assert_kernel_only other_pos
assert_kernel_only signs_a
assert_kernel_only signs_c
assert_kernel_only brackets
assert_kernel_only k1_iff
assert_kernel_only major_iff

theorem interior : 0 < cutoffC ∧ cutoffC < cutoffA ∧ cutoffA < 1 := by
  obtain ⟨al,au,cl,cu⟩ := brackets
  exact ⟨lt_trans (by norm_num) cl, lt_trans cu (lt_trans (by norm_num) al), lt_trans au (by norm_num)⟩

def atA := pairLaw Row.a Row.d cutoffA (interior.1.trans interior.2.1).le interior.2.2.le
def atC := pairLaw Row.c Row.d cutoffC interior.1.le (interior.2.1.trans interior.2.2).le

/-- Both threshold laws yield the same two readings despite their unequal
alternate ring-F populations. These are predicted values on the library. -/
theorem collision :
    atA.mean L / atA.mean R = atC.mean L / atC.mean R ∧
    atA.mean S / atA.mean other = atC.mean S / atC.mean other ∧
    atC.mean (RingContactRange.bit alt) < atA.mean (RingContactRange.bit alt) := by
  have ha : alt .a = false := by decide +kernel
  have hc : alt .c = false := by decide +kernel
  have hd : alt .d = true := by decide +kernel
  unfold atA atC
  simp only [mean_pair]
  refine ⟨?_,?_,?_⟩
  · simp only [cutoffA, cutoffC, m, margin, det, normalized, L, R, S, other]
    norm_cast
    decide +kernel
  · simp only [cutoffA, cutoffC, m, margin, det, normalized, L, R, S, other]
    norm_cast
    decide +kernel
  · simpa [RingContactRange.bit, ha, hc, hd] using interior.2.1

assert_kernel_only interior
assert_kernel_only collision

end
end TetraStereo.Engine.RingContactRatioSwitch
