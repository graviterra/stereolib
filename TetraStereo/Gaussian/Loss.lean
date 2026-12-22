import TetraStereo.Gaussian.Game

/-!
A failed detection counts as no click. Each test has its own efficiency,
shared by the three preparations. The preparation traces can also be below one.
-/
noncomputable section
namespace GaussianNoise.Loss
open Game
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def column (x a b c : H) (s t u : ℝ) := click s a x - click t b x - click u c x

def score (x y z a b c : H) (s t u e f g : ℝ) :=
  (6 + e * column x a b c s t u + f * column y b c a t u s +
    g * column z c a b u s t) / 9

def plane (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (p : ℝ) :=
  ∃ (x y z a b c : H) (s t u e f g : ℝ),
    ‖x‖^2 = 1 ∧ ‖y‖^2 = 1 ∧ ‖z‖^2 = 1 ∧
    ‖a‖ ≤ s ∧ s ≤ 1 ∧ ‖b‖ ≤ t ∧ t ≤ 1 ∧ ‖c‖ ≤ u ∧ u ≤ 1 ∧
    e ∈ Set.Icc (0 : ℝ) 1 ∧ f ∈ Set.Icc (0 : ℝ) 1 ∧ g ∈ Set.Icc (0 : ℝ) 1 ∧
    p = score x y z a b c s t u e f g

lemma click_range (x a : H) (s : ℝ) (hx : ‖x‖^2 = 1) (ha : ‖a‖ ≤ s) :
    0 ≤ click s a x ∧ click s a x ≤ s := by
  have hx' : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  have h := abs_real_inner_le_norm a x
  rw [hx', mul_one] at h
  obtain ⟨hl,hu⟩ := abs_le.mp (h.trans ha)
  unfold click
  constructor <;> linarith

lemma column_le (x a b c : H) (s t u : ℝ)
    (hx : ‖x‖^2 = 1) (ha : ‖a‖ ≤ s) (hs : s ≤ 1) (hb : ‖b‖ ≤ t) (hc : ‖c‖ ≤ u) :
    column x a b c s t u ≤ 1 := by
  unfold column
  linarith [(click_range x a s hx ha).2, (click_range x b t hx hb).1,
    (click_range x c u hx hc).1]

/-- If any column is nonpositive only two can contribute. Otherwise thinning
can only decrease the total. The parameter k is the width of the efficiency interval. -/
lemma thin {d₁ d₂ d₃ e f g k : ℝ} (h₁ : d₁ ≤ 1) (h₂ : d₂ ≤ 1) (h₃ : d₃ ≤ 1)
    (sum : d₁ + d₂ + d₃ ≤ 3/2) (he : e ∈ Set.Icc 0 k) (hf : f ∈ Set.Icc 0 k)
    (hg : g ∈ Set.Icc 0 k) : e*d₁ + f*d₂ + g*d₃ ≤ 2*k := by
  have a := (mul_le_of_le_one_right he.1 h₁).trans he.2
  have b := (mul_le_of_le_one_right hf.1 h₂).trans hf.2
  have c := (mul_le_of_le_one_right hg.1 h₃).trans hg.2
  rcases le_total d₁ 0 with h|h
  · linarith [mul_nonpos_of_nonneg_of_nonpos he.1 h]
  rcases le_total d₂ 0 with i|i
  · linarith [mul_nonpos_of_nonneg_of_nonpos hf.1 i]
  rcases le_total d₃ 0 with j|j
  · linarith [mul_nonpos_of_nonneg_of_nonpos hg.1 j]
  have hk := he.1.trans he.2
  linarith only [mul_le_mul_of_nonneg_right he.2 h, mul_le_mul_of_nonneg_right hf.2 i,
    mul_le_mul_of_nonneg_right hg.2 j, mul_le_mul_of_nonneg_left sum hk, hk]

/-- A common lower bound r on the three efficiencies interpolates between
8/9 and the lossless 5/6 bound. -/
theorem floor_ceiling (x y z a b c : H) (s t u e f g r : ℝ)
    (hx : ‖x‖^2 = 1) (hy : ‖y‖^2 = 1) (hz : ‖z‖^2 = 1)
    (ha : ‖a‖ ≤ s) (hs : s ≤ 1) (hb : ‖b‖ ≤ t) (ht : t ≤ 1)
    (hc : ‖c‖ ≤ u) (hu : u ≤ 1) (hr : 0 ≤ r)
    (he : e ∈ Set.Icc r 1) (hf : f ∈ Set.Icc r 1) (hg : g ∈ Set.Icc r 1) :
    score x y z a b c s t u e f g ≤ 8/9 - r/18 := by
  have h := plane_ceiling x y z a b c s t u hx hy hz ha hs hb ht hc hu
  have sum : column x a b c s t u + column y b c a t u s + column z c a b u s t ≤ 3/2 := by
    unfold column
    unfold margin at h
    linarith only [h]
  have shift : ∀ v ∈ Set.Icc r 1, v-r ∈ Set.Icc 0 (1-r) :=
    fun _ hv => ⟨sub_nonneg.mpr hv.1, by linarith only [hv.2]⟩
  have h' := thin (column_le x a b c s t u hx ha hs hb hc)
    (column_le y b c a t u s hy hb ht hc ha) (column_le z c a b u s t hz hc hu ha hb)
    sum (shift _ he) (shift _ hf) (shift _ hg)
  unfold score
  linarith only [h', mul_le_mul_of_nonneg_left sum hr]

theorem ceiling {p : ℝ} (hp : plane H p) : p ≤ 8/9 := by
  obtain ⟨x,y,z,a,b,c,s,t,u,e,f,g,hx,hy,hz,ha,hs,hb,ht,hc,hu,he,hf,hg,rfl⟩ := hp
  simpa using floor_ceiling x y z a b c s t u e f g 0 hx hy hz ha hs hb ht hc hu
    (le_refl _) he hf hg

/-- Two antipodal states, zero trace for preparation three, test three disabled. -/
theorem attained (x : H) (hx : ‖x‖ = 1) : plane H (8/9) := by
  refine ⟨x,-x,x,x,-x,0,1,1,0,1,1,0,?_⟩
  norm_num [Set.mem_Icc, hx, score, column, click, inner_neg_left, inner_neg_right,
    real_inner_self_eq_norm_sq]

theorem product_gap {p : ℝ} (hp : plane H p) : 5/72 ≤ win 1 ((1/4)^2) - p := by
  linarith [ceiling hp, product_game.2.1]

#print axioms floor_ceiling
#print axioms ceiling
#print axioms attained
#print axioms product_gap
end GaussianNoise.Loss
