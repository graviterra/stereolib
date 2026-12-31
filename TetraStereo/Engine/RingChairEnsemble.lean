import TetraStereo.Engine.RingMethylChair
import TetraStereo.Engine.RingVicinal

/-!
# What two longer vicinal contacts force without a conformer list
Their common observable is the sum over two arms. A joint event in
a single placement is that both H–C–C–H projections are obtuse.
The finite ensemble can have any size and arbitrary real weights.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingChairEnsemble
open RingVicinal RingMethylChair
noncomputable section

abbrev Placement := Nat → V
def D (g : Placement) (i : Nat) := g 4 - g i
def U (g : Placement) (i : Nat) := g (2*i+8) - g i
def W (g : Placement) (j : Nat) := g j - g 4
def admissible (g : Placement) : Prop :=
  allowed (D g 3) (U g 3) (W g 15) ∧ allowed (D g 5) (U g 5) (W g 15)
def joint (g : Placement) : Prop :=
  obtuse (D g 3) (U g 3) (W g 15) ∧ obtuse (D g 5) (U g 5) (W g 15)
def total (g : Placement) (j : Nat) :=
  rateV (D g 3) (U g 3) (W g j) + rateV (D g 5) (U g 5) (W g j)

open Classical in
def indicator (g : Placement) : ℝ := if joint g then 1 else 0

theorem state_bound (g : Placement) (h : admissible g) :
    3486 - 1234 * indicator g ≤ total g 15 := by
  have a := rates _ _ _ h.1
  have b := rates _ _ _ h.2
  unfold indicator total
  split
  · linarith only [a.1,b.1]
  · rename_i hj
    by_cases hi : obtuse (D g 3) (U g 3) (W g 15)
    · linarith only [a.1,b.2 (fun hk => hj ⟨hi,hk⟩)]
    · linarith only [a.2 hi,b.1]

variable {I : Type} [Fintype I]
def avg (p : I → ℝ) (g : I → Placement) (f : Placement → ℝ) :=
  ∑ i, p i * f (g i)

theorem continuous_floor (p : I → ℝ) (g : I → Placement)
    (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1) (h : ∀ i, admissible (g i)) :
    (3486 - avg p g (fun x => total x 15)) / 1234 ≤ avg p g indicator := by
  have lb : ∑ i, p i * (3486 - 1234 * indicator (g i)) ≤
      ∑ i, p i * total (g i) 15 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (state_bound _ (h i)) (hp i)
  simp only [mul_sub, show ∀ i, p i * (1234 * indicator (g i)) =
      1234 * (p i * indicator (g i)) from fun i => by ring,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, one] at lb
  unfold avg
  linarith only [lb]

theorem robust (p : I → ℝ) (g : I → Placement)
    (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1) (h : ∀ i, admissible (g i))
    (hit : avg p g (fun x => total x 15) ≤ 105/100 * (long equatorial : ℝ)) :
    74/100 < avg p g indicator := by
  have upper : (long equatorial : ℝ) < 2450 := by exact_mod_cast contrasts.2.1
  linarith only [upper,hit,continuous_floor p g hp one h]

theorem exact_floor (p : I → ℝ) (g : I → Placement)
    (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1) (h : ∀ i, admissible (g i))
    (hit : avg p g (fun x => total x 15) = (long equatorial : ℝ)) :
    8395/10000 < avg p g indicator := by
  have upper : (long equatorial : ℝ) < 2450 := by exact_mod_cast contrasts.2.1
  linarith only [upper,hit,continuous_floor p g hp one h]

assert_kernel_only state_bound
assert_kernel_only continuous_floor
assert_kernel_only robust
assert_kernel_only exact_floor
end
end TetraStereo.Engine.RingChairEnsemble
