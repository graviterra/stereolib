import TetraStereo.Combinatorics.UniversalMolClarXYZModulus

/-! # Stable separation of two terms with opposite multipliers -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {y z : Bits I} {A : Pair E → ℂ} {ε : ℝ}

def total (c : Chart E) (S : Finset (Pair E)) (A : Pair E → ℂ) (z : Bits I) :=
  ∑ d ∈ S, A d * ordered (edge c z) d
def Within (c : Chart E) (S : Finset (Pair E)) (A : Pair E → ℂ) (ε : ℝ) :=
  ∀ z, ‖total c S A z‖ ≤ ε
def bothSum (c : Chart E) (S : Finset (Pair E)) (A : Pair E → ℂ) (v b : I) (z : Bits I) :=
  single c S A v b false z + single c S A v b true z
def bothSub (c : Chart E) (S : Finset (Pair E)) (A : Pair E → ℂ) (v b : I) (z : Bits I) :=
  single c S A v b false z - single c S A v b true z

theorem pieces (k : Rim c S v a b) (g : Covered c S) (A : Pair E → ℂ) (z : Bits I) :
    bothSum c S A v b z + double c S A v b z = total c S A z := by
  simp only [bothSum,single,double,contribution,sum_filter,←sum_add_distrib,total]
  apply sum_congr rfl
  intro d hd
  have n := g _ _ k.last k.high k.varies _ hd
  by_cases m : d.1.val v = b <;> by_cases l : d.2.val v = b <;>
    simp [Single,Full,Empty,layer,m,l] at n ⊢

theorem average {p q : ℂ} (h : ‖p+q‖ ≤ ε) (g : ‖p-q‖ ≤ ε) : ‖p‖ ≤ ε ∧ ‖q‖ ≤ ε := by
  have x := (norm_add_le (p+q) (p-q)).trans (add_le_add h g)
  have y := (norm_sub_le (p+q) (p-q)).trans (add_le_add h g)
  rw [show p+q+(p-q) = 2*p by ring,norm_mul,Complex.norm_ofNat] at x
  rw [show p+q-(p-q) = 2*q by ring,norm_mul,Complex.norm_ofNat] at y
  constructor <;> linarith

theorem Oppose.difference {m : ℂ} (o : Oppose c S v b y z m) (n : m ≠ 0)
    (A : Pair E → ℂ) : ‖bothSum c S A v b y‖ = ‖bothSub c S A v b z‖ := by
  have f : bothSum c S A v b y = m * bothSub c S A v b z := by
    unfold bothSum bothSub single
    rw [(o false).eq A,(o true).eq A]
    simp [mul_add,sub_eq_add_neg]
  rw [f,norm_mul]
  by_cases h : ‖m‖ = 1
  · rw [h,one_mul]
  have zero (s : Bool) : single c S A v b s z = 0 := by
    have ne : (if s then -m else m) ≠ 0 := by split <;> simp [n]
    have t := (o s).norm_eq ne A
    rw [(o s).eq A,norm_mul,show ‖(if s then -m else m)‖ = ‖m‖ by cases s <;> simp] at t
    by_contra u
    exact h (mul_right_cancel₀ (norm_ne_zero_iff.mpr u) (t.trans (one_mul _).symm))
  rw [bothSub,zero,zero,sub_zero,norm_zero,mul_zero]

theorem each_single (h : ‖bothSum c S A v b z‖ ≤ ε) (g : ‖bothSub c S A v b z‖ ≤ ε)
    (s : Bool) : ‖single c S A v b s z‖ ≤ ε := by
  cases s
  · exact (average h g).1
  exact (average h g).2

theorem Top.estimate (k : Top c S v u a b) (g : Covered c S) (r : Within c S A ε)
    (eq : z (.inl a) = z (.inr u)) :
    ‖double c S A v b z‖ ≤ ε ∧ ‖bothSum c S A v b z‖ ≤ ε := by
  apply average
  · rw [add_comm,pieces k.toRim g];exact r z
  have t := r (toggle z v b)
  rw [←pieces k.toRim g] at t
  unfold bothSum double single at t ⊢
  rw [(k.reverse g eq false).eq A,(k.reverse g eq true).eq A,(k.steady z).eq A] at t
  simpa only [neg_one_mul,one_mul,sub_eq_add_neg,neg_add,add_comm] using t

assert_kernel_only Oppose.difference
assert_kernel_only Top.estimate
end
end TetraStereo.Clar.XYZ
