import TetraStereo.Engine.RingAlkeneExactGeometry
import TetraStereo.Combinatorics.HexagonOrbitFrame

/-!
# Recovering orientation from cross distances

For two ordered quartets the product of their signed volumes is fixed by
nine double differences of the squared distances between them. In particular
independent additive offsets for each row and column disappear. No distances
internal to either quartet are required when the quartets are disjoint.

For a complete distance table one nonflat reference sign fixes the entire
signed volume function. Central inversion realizes its opposite, including
the case in which the two functions coincide because all volumes vanish.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingOrientationTransfer

open TetraStereo.Combinatorics.HexagonStrip
open TetraStereo.Combinatorics.HexagonOrbit (mixed_gram same_of_sign)
open scoped InnerProductSpace

noncomputable section

abbrev Q (I : Type) := I × I × I × I

variable {I : Type} {p p' : I → V} {q r : Q I}

def legs (q : Q I) : List I := [q.2.1, q.2.2.1, q.2.2.2]

def sites (q : Q I) : List I := q.1 :: legs q

/-- Signed sixfold tetrahedral volume in the indicated vertex order. -/
def vol (p : I → V) (q : Q I) : ℝ :=
  det (p q.2.1 - p q.1) (p q.2.2.1 - p q.1) (p q.2.2.2 - p q.1)

def Cross (p p' : I → V) (q r : Q I) : Prop :=
  ∀ i ∈ sites q, ∀ j ∈ sites r, ‖p i - p j‖ = ‖p' i - p' j‖

def Same (p p' : I → V) : Prop :=
  ∀ i j, ‖p i - p j‖ = ‖p' i - p' j‖

def contrast (p : I → V) (a i e j : I) : ℝ :=
  (‖p i - p e‖^2 + ‖p a - p j‖^2 - ‖p i - p j‖^2 - ‖p a - p e‖^2) / 2

theorem contrast_eq (p : I → V) (a i e j : I) :
    contrast p a i e j = ⟪p i - p a, p j - p e⟫_ℝ := by
  simp only [contrast, norm_sub_sq_real, inner_sub_left, inner_sub_right]
  ring

theorem contrast_product
    (h : ∀ i ∈ legs q, ∀ j ∈ legs r,
      contrast p q.1 i r.1 j = contrast p' q.1 i r.1 j) :
    vol p q * vol p r = vol p' q * vol p' r := by
  simp only [legs, List.forall_mem_cons, contrast_eq] at h
  obtain ⟨⟨h11,h12,h13,_⟩, ⟨h21,h22,h23,_⟩, ⟨h31,h32,h33,_⟩, _⟩ := h
  simp only [vol, mixed_gram, h11, h12, h13, h21, h22, h23, h31, h32, h33]

/-- Row and column offsets on the squared cross distances cancel exactly. -/
theorem offsets (s t : I → ℝ)
    (h : ∀ i ∈ sites q, ∀ j ∈ sites r,
      ‖p i - p j‖^2 = ‖p' i - p' j‖^2 + s i + t j) :
    vol p q * vol p r = vol p' q * vol p' r := by
  apply contrast_product
  intro i hi j hj
  have a : q.1 ∈ sites q := List.mem_cons_self
  have b : r.1 ∈ sites r := List.mem_cons_self
  have ai : i ∈ sites q := List.mem_cons_of_mem _ hi
  have bj : j ∈ sites r := List.mem_cons_of_mem _ hj
  unfold contrast
  rw [h i ai _ b, h _ a j bj, h i ai j bj, h _ a _ b]
  ring

theorem cross_product (h : Cross p p' q r) :
    vol p q * vol p r = vol p' q * vol p' r := by
  apply offsets (fun _ => 0) (fun _ => 0)
  intro i hi j hj
  rw [h i hi j hj, add_zero, add_zero]

theorem sign_transfer (h : Cross p p' q r) (agree : 0 < vol p q * vol p' q) :
    0 < vol p r ↔ 0 < vol p' r := by
  have nz : vol p q ≠ 0 := by
    intro z
    rw [z, zero_mul] at agree
    exact (lt_irrefl _) agree
  have hs := mul_self_pos.mpr nz
  calc
    0 < vol p r ↔ 0 < (vol p q * vol p q) * vol p r := (mul_pos_iff_of_pos_left hs).symm
    _ ↔ 0 < (vol p q * vol p' q) * vol p' r := by
      rw [mul_assoc, cross_product h, ← mul_assoc]
    _ ↔ _ := mul_pos_iff_of_pos_left agree

theorem same_cross (h : Same p p') (q r : Q I) : Cross p p' q r :=
  fun i _ j _ => h i j

theorem square (h : Same p p') (q : Q I) : vol p q ^ 2 = vol p' q ^ 2 := by
  rw [sq, sq]
  exact cross_product (same_cross h q q)

theorem anchor (h : Same p p') (nz : vol p q ≠ 0)
    (agree : 0 < vol p q ↔ 0 < vol p' q) (r : Q I) : vol p r = vol p' r := by
  have e := same_of_sign (square h q) (decide_eq_decide.mpr agree)
  apply mul_left_cancel₀ nz
  rw [cross_product (same_cross h q r), e]

theorem dichotomy (h : Same p p') :
    (∀ r, vol p r = vol p' r) ∨ (∀ r, vol p r = -vol p' r) := by
  by_cases hz : ∀ q, vol p q = 0
  · left
    intro r
    have eq := square h r
    rw [hz r, zero_pow (by decide : (2 : ℕ) ≠ 0)] at eq
    exact (hz r).trans (sq_eq_zero_iff.mp eq.symm).symm
  obtain ⟨q,nz⟩ := not_forall.mp hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (square h q) with eq | eq
  · left
    exact anchor h nz (by rw [eq])
  right
  intro r
  apply mul_left_cancel₀ nz
  rw [cross_product (same_cross h q r), eq]
  ring

theorem neg_same (p : I → V) : Same p (-p) := by
  intro i j
  simp only [Pi.neg_apply, neg_sub_neg, norm_sub_rev (p j) (p i)]

theorem neg_vol (p : I → V) (q : Q I) : vol (-p) q = -vol p q := by
  simp only [vol, det, Pi.neg_apply, PiLp.sub_apply, PiLp.neg_apply]
  ring

theorem exact_range (p : I → V) (f : Q I → ℝ) :
    (∃ p', Same p p' ∧ vol p' = f) ↔ f = vol p ∨ f = -vol p := by
  constructor
  · rintro ⟨p',h,rfl⟩
    rcases dichotomy h with e | e
    · exact Or.inl (funext fun r => (e r).symm)
    right
    funext r
    rw [Pi.neg_apply, e r, neg_neg]
  rintro (rfl | rfl)
  · exact ⟨p, fun _ _ => rfl, rfl⟩
  exact ⟨-p, neg_same p, funext (neg_vol p)⟩

assert_kernel_only contrast_eq
assert_kernel_only contrast_product
assert_kernel_only offsets
assert_kernel_only cross_product
assert_kernel_only sign_transfer
assert_kernel_only same_cross
assert_kernel_only square
assert_kernel_only anchor
assert_kernel_only dichotomy
assert_kernel_only neg_same
assert_kernel_only neg_vol
assert_kernel_only exact_range

end
end TetraStereo.Engine.RingOrientationTransfer
