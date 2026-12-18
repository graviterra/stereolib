import TetraStereo.Combinatorics.FourLawUMultiplicity

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n p : ℕ} [NeZero n] {x b : Word n} {f g : Scalar n} {t : ℝ}

def dot (x : Word n) (g f : Scalar n) : ℝ := ∑ z ∈ blocks x, g z * f z
def mass (x : Word n) (f : Scalar n) : ℝ := ∑ z ∈ blocks x, f z ^ 2

theorem mass_nonneg (x : Word n) (f : Scalar n) : 0 ≤ mass x f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem dot_self (x : Word n) (f : Scalar n) : dot x f f = mass x f := by
  simp only [dot,mass,sq]

theorem swap (x : Word n) (f g : Scalar n) : dot x f g = dot x g f :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem cs (x : Word n) (f g : Scalar n) : dot x f g ^ 2 ≤ mass x f * mass x g :=
  sum_mul_sq_le_sq_mul_sq _ _ _

structure Projector (x : Word n) where
  P : MatrixK n
  cost : ∀ z, Order raw 2 (P z)
  rep : ∀ z ∈ blocks x, ∀ f, Order raw 2 f → dot x (P z) f = f z

/-- Reproduction for the full quadratic space, including when the monomial
Gram matrix has redundant columns. -/
theorem full_basis (x : Word n) :
    ∃ F : Fin (capacity x) → Scalar n, Ortho x F ∧
      (∀ i, Order raw 2 (F i)) ∧
      ∀ b ∈ blocks x, ∀ f, Order raw 2 f → dot x (kernel F b) f = f b := by
  let B := stdOrthonormalBasis ℝ (tests x)
  have get (i : Fin (capacity x)) :
      ∃ f : Scalar n, Order raw 2 f ∧ ∀ b : blocks x, f b.val = (B i).val b :=
    (B i).property
  choose F o e using get
  refine ⟨F,?_,o,?_⟩
  · intro i j
    have a := orthonormal_iff_ite.mp B.orthonormal j i
    change inner ℝ (B j).val (B i).val = _ at a
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct] at a
    rw [← sum_coe_sort (blocks x)]
    simp only [e]
    simpa only [Pi.star_apply,star_trivial,eq_comm (a := j)] using a
  intro b hb f of'
  let v : tests x := ⟨WithLp.toLp 2 (fun z : blocks x => f z.val), f,of',fun _ => rfl⟩
  have expand (i) : inner ℝ (B i) v = dot x (F i) f := by
    change inner ℝ (B i).val v.val = _
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,dot,← sum_coe_sort (blocks x)]
    simp only [Pi.star_apply,star_trivial,e]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have u := congrArg (fun w : tests x => w.val ⟨b,hb⟩) (B.sum_repr' v)
  change (∑ i, inner ℝ (B i) v • B i : tests x).val ⟨b,hb⟩ = f b at u
  rw [Submodule.coe_sum,WithLp.ofLp_sum,Finset.sum_apply] at u
  simp only [SetLike.val_smul,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,expand] at u
  rw [dot]
  simp only [kernel,sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc,← mul_sum]
  rw [← u]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm (F i b)]
  exact congrArg (dot x (F i) f * ·) (e i ⟨b,hb⟩)

omit [NeZero n] in
theorem kernel_cost {r : ℕ} {F : Fin r → Scalar n} (o : ∀ i, Order raw 2 (F i))
    (b : Word n) : Order raw 2 (kernel F b) :=
  Order.sum' _ (f := fun i z => F i b * F i z) fun i => (Order.const _).mul (o i)

theorem exists_projector (x : Word n) : Nonempty (Projector x) := by
  obtain ⟨F,_,o,h⟩ := full_basis x
  exact ⟨kernel F,kernel_cost o,h⟩

assert_kernel_only full_basis
assert_kernel_only exists_projector

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
