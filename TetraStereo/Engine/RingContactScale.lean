import TetraStereo.Engine.RingContactSwap

/-!
# What changes when the second contact supplies the scale?

A quotient of two means is the mean of the pointwise quotient after
a positive change of weights. This change is invertible. Two ratios with
a common reference therefore inherit the planar test on normalized rows.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactScale
open RingContactAffine RingContactLaw RingContactLine RingContactSingle
open RingContactSimplex
noncomputable section
variable {X : Type*} {D : X → ℝ}

theorem mean_pos (pos : ∀ x, 0 < D x) (μ : Law X) : 0 < μ.mean D := by
  obtain ⟨_,i,p,rfl⟩ := occupied μ
  exact lt_of_lt_of_le (mul_pos p (pos (μ.site i))) (Finset.single_le_sum
    (f := fun j => μ.weight j * D (μ.site j))
    (fun j _ => mul_nonneg (μ.nonneg j) (pos _).le) (Finset.mem_univ i))

def tilt (pos : ∀ x, 0 < D x) (μ : Law X) : Law X where
  size := μ.size
  site := μ.site
  weight i := (μ.weight i * D (μ.site i)) / μ.mean D
  nonneg i := div_nonneg (mul_nonneg (μ.nonneg i) (pos _).le) (mean_pos pos μ).le
  total := by
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ (mean_pos pos μ).ne'

theorem retains (pos : ∀ x, 0 < D x) (μ : Law X) (x : X) :
    Positive (tilt pos μ) x ↔ Positive μ x := by
  constructor
  · rintro ⟨i,h,e⟩
    refine ⟨i,lt_of_le_of_ne (μ.nonneg i) ?_,e⟩
    intro zero
    change 0 < μ.weight i * D (μ.site i) / μ.mean D at h
    simp [← zero] at h
  · rintro ⟨i,h,e⟩
    exact ⟨i,div_pos (mul_pos h (pos _)) (mean_pos pos μ),e⟩

def normalized (F D : X → ℝ) (x : X) := F x / D x

theorem ratio (pos : ∀ x, 0 < D x) (μ : Law X) (F : X → ℝ) :
    (tilt pos μ).mean (normalized F D) = μ.mean F / μ.mean D := by
  have eq (i : Fin μ.size) : μ.weight i * D (μ.site i) / μ.mean D * (F (μ.site i) / D (μ.site i))
      = μ.weight i * F (μ.site i) / μ.mean D := by
    have p := (pos (μ.site i)).ne'
    have q := (mean_pos pos μ).ne'
    field_simp
  change ∑ i, μ.weight i * D (μ.site i) / μ.mean D * (F (μ.site i) / D (μ.site i)) = _
  simp only [eq]
  simp only [div_eq_mul_inv,← Finset.sum_mul,Law.mean]

theorem untilt (pos : ∀ x, 0 < D x) (μ : Law X) (g : X → ℝ) :
    (tilt (D := fun x => (D x)⁻¹) (fun x => inv_pos.mpr (pos x)) (tilt pos μ)).mean g =
    μ.mean g := by
  let f := fun x => g x / D x
  have h : normalized f (fun x => (D x)⁻¹) = g := by
    funext x
    exact div_inv_eq_mul _ _ |>.trans (div_mul_cancel₀ _ (pos x).ne')
  have h' : normalized (fun _ => 1) D = fun x => (D x)⁻¹ := by
    funext x
    exact one_div _
  have eq := ratio (D := fun x => (D x)⁻¹) (fun x => inv_pos.mpr (pos x)) (tilt pos μ) f
  have inv := ratio pos μ (fun _ => 1)
  rw [h'] at inv
  rw [h,show f = normalized g D from rfl,ratio pos,inv] at eq
  have one : μ.mean (fun _ => 1) = 1 := by simp [Law.mean,μ.total]
  rw [one] at eq
  have q := (mean_pos pos μ).ne'
  rw [eq]
  field_simp

theorem tilt_congr (pos : ∀ x, 0 < D x) {μ ν : Law X}
    (agree : ∀ g, ν.mean g = μ.mean g) (g : X → ℝ) :
    (tilt pos ν).mean g = (tilt pos μ).mean g := by
  have e : normalized (fun x => g x * D x) D = g := by
    funext x
    exact mul_div_cancel_right₀ _ (pos x).ne'
  have a := ratio pos ν (fun x => g x * D x)
  have b := ratio pos μ (fun x => g x * D x)
  rw [e,agree,agree D] at a
  rw [e] at b
  exact a.trans b.symm

def TwoRatios (F H D : X → ℝ) (μ : Law X) : Prop :=
  ∀ ν : Law X, ν.mean F / ν.mean D = μ.mean F / μ.mean D →
    ν.mean H / ν.mean D = μ.mean H / μ.mean D → ∀ g, ν.mean g = μ.mean g

/-- The test on normalized rows uses the original positive support.
Numerical weights should be converted back using the reciprocal reference. -/
theorem two_ratios_iff (pos : ∀ x, 0 < D x) (F H : X → ℝ) (μ : Law X) :
    TwoRatios F H D μ ↔ Determines (normalized F D) (normalized H D) μ := by
  have inv (x : X) : 0 < (D x)⁻¹ := inv_pos.mpr (pos x)
  rw [← support_invariant (retains pos μ)]
  constructor
  · intro unique ξ f k
    let ν := tilt inv ξ
    have undo (g : X → ℝ) : (tilt pos ν).mean g = ξ.mean g := by
      have t := untilt inv ξ g
      simpa only [inv_inv] using t
    have agree : ∀ g, ν.mean g = μ.mean g := unique ν
      (by rw [← ratio pos,← ratio pos,undo,f])
      (by rw [← ratio pos,← ratio pos,undo,k])
    exact fun g => (undo g).symm.trans (tilt_congr pos agree g)
  · intro unique ν f k g
    have agree := unique (tilt pos ν) (by rw [ratio,ratio,f]) (by rw [ratio,ratio,k])
    exact (untilt pos ν g).symm.trans ((tilt_congr inv agree g).trans (untilt pos μ g))

/-- A lone ratio cannot identify a mixture on two labels if a third
label is available. Repeating the numerator gives just one constraint. -/
theorem one_ratio_fails {μ : Law X} {a b c : X} (pos : ∀ x, 0 < D x) (F : X → ℝ)
    (ha : Positive μ a) (hb : Positive μ b) (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) :
    ¬ TwoRatios F F D μ :=
  fun h => ambiguous (F := normalized F D) ha hb ab ca cb ((two_ratios_iff pos F F μ).mp h)

open RingContactExample RingContactReplay.Alkaloid
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem reference_pos (x : Row) : 0 < R x := by
  unfold R
  norm_cast
  cases x <;> decide +kernel

theorem normalized_side : OneSide (normalized L R) (normalized S R) .c .d := by
  right
  intro x hc hd
  unfold det normalized L S R
  norm_cast
  cases x
  · decide +kernel
  · decide +kernel
  · exact (hc rfl).elim
  · exact (hd rfl).elim
  · decide +kernel

/-- For every major–K2 mixture the L/R ratio alone loses the distribution.
Keeping S/R as well recovers it, even when the absolute scale is unknown. -/
theorem restore {μ : Law Row} (p : Supported μ (fun x => x = .c ∨ x = .d)) :
    ¬ TwoRatios L L R μ ∧ TwoRatios L S R μ := by
  have lt : normalized L R .a < normalized L R .c ∧
      normalized L R .c < normalized L R .d ∧ normalized L R .d < normalized L R .e := by
    unfold normalized L R
    norm_cast
    decide +kernel
  obtain ⟨x,hx⟩ := occupied μ
  rw [two_ratios_iff reference_pos,two_ratios_iff reference_pos]
  refine ⟨?_,sufficient p (Or.inl lt.2.1.ne) normalized_side⟩
  rcases p x hx with e|e
  · exact internal_ambiguous (μ := μ) (e ▸ hx) lt.1 lt.2.1
  · exact internal_ambiguous (μ := μ) (e ▸ hx) lt.2.1 lt.2.2

def residual (x : Row) := L x * R .c - L .c * R x
def fraction := -residual .a / (residual .d - residual .a)

theorem alias_fraction :
    69158/10000000 < fraction ∧ fraction < 69159/10000000 ∧ residual .a < residual .d := by
  rw [show (69158/10000000 : ℝ) = ↑(69158/10000000 : ℚ) by norm_num,
      show (69159/10000000 : ℝ) = ↑(69159/10000000 : ℚ) by norm_num]
  unfold fraction residual L R
  norm_cast
  decide +kernel

/-- The fraction is an alternative in the model, not an experimental estimate. -/
theorem exact_alias :
    ∃ μ : Law Row, μ.mean L / μ.mean R = L .c / R .c ∧
      μ.mean (fun x => match x with | .d => 1 | _ => 0) = fraction ∧
      Supported μ (fun x => x = .a ∨ x = .d) := by
  obtain ⟨a,b,e⟩ := alias_fraction
  have t : fraction * (residual .d - residual .a) = -residual .a :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr e.ne')
  let μ := pairLaw Row.a Row.d fraction (by linarith only [a]) (by linarith only [b])
  refine ⟨μ,?_,by simp [μ,mean_pair],?_⟩
  · rw [div_eq_div_iff (mean_pos reference_pos μ).ne' (reference_pos _).ne']
    unfold μ
    rw [mean_pair,mean_pair]
    unfold residual at t
    linarith only [t]
  · rintro _ ⟨i,_,rfl⟩
    change (if i = (0 : Fin 2) then Row.a else Row.d) = .a ∨
      (if i = (0 : Fin 2) then Row.a else Row.d) = .d
    split <;> simp

assert_kernel_only mean_pos
assert_kernel_only retains
assert_kernel_only ratio
assert_kernel_only untilt
assert_kernel_only tilt_congr
assert_kernel_only two_ratios_iff
assert_kernel_only one_ratio_fails
assert_kernel_only reference_pos
assert_kernel_only normalized_side
assert_kernel_only restore
assert_kernel_only alias_fraction
assert_kernel_only exact_alias
end
end TetraStereo.Engine.RingContactScale
