import TetraStereo.Combinatorics.FourLawSZOrbitSpectral
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Field obstructions for the rotation proof. -/
namespace TetraStereo.Four.Rotate
noncomputable section
open Polynomial IsCyclotomicExtension
open scoped IntermediateField
variable {K : Type*} [Field K] [CharZero K] {m n : ℕ}
set_option maxHeartbeats 1000000

/-- A prime-order root with prime at least five and coprime to the conductor
does not satisfy a monic quadratic over the cyclotomic field. -/
theorem no_quadratic [NeZero m] [IsCyclotomicExtension {m} ℚ K]
    {E : Type*} [Field E] [CharZero E] [Algebra K E] {z : E}
    (prime : n.Prime) (large : 5 ≤ n) (disjoint : m.Coprime n)
    (power : z^n = 1) (ne : z ≠ 1) (c d : K)
    (eq : z^2 - algebraMap K E c*z + algebraMap K E d = 0) : False := by
  haveI : Fact n.Prime := ⟨prime⟩
  have integ : IsIntegral K z :=
    ⟨X^n - C (1:K), monic_X_pow_sub_C _ prime.ne_zero, by simp [power]⟩
  let f : K[X] := C 1 * X^2 + C (-c)*X + C d
  have deg : f.natDegree = 2 := natDegree_quadratic one_ne_zero
  have nf : f ≠ 0 := fun e => by simp [e] at deg
  have root : aeval z f = 0 := by
    simp only [f,map_add,map_mul,map_pow,aeval_X,aeval_C,map_neg,map_one]
    linear_combination eq
  have hi : Module.finrank K K⟮z⟯ ≤ 2 := by
    rw [IntermediateField.adjoin.finrank integ,← deg]
    exact natDegree_le_of_dvd (minpoly.dvd K z root) nf
  letI := IntermediateField.adjoin.finiteDimensional integ
  letI := IsCyclotomicExtension.finiteDimensional {m} ℚ K
  letI := FiniteDimensional.trans ℚ K K⟮z⟯
  have zeta := (zeta_spec m ℚ K).map_of_injective (algebraMap K K⟮z⟯).injective
  let u : K⟮z⟯ := ⟨z,IntermediateField.mem_adjoin_simple_self K z⟩
  have pu : IsPrimitiveRoot u n := by
    apply IsPrimitiveRoot.of_map_of_injective (f := K⟮z⟯.val) _ K⟮z⟯.val.injective
    exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime power ne)
  have key := IsPrimitiveRoot.lcm_totient_le_finrank zeta pu
    (cyclotomic.irreducible_rat (Nat.lcm_pos (NeZero.pos m) prime.pos))
  rw [← Module.finrank_mul_finrank ℚ K K⟮z⟯,IsCyclotomicExtension.finrank K
    (cyclotomic.irreducible_rat (NeZero.pos m)), disjoint.lcm_eq_mul,
    Nat.totient_mul disjoint,Nat.totient_prime prime] at key
  have low := Nat.le_of_mul_le_mul_left key (Nat.totient_pos.mpr (NeZero.pos m))
  omega

/-- Existence of a moving, periodic slope in a cyclotomic field contradicts
the lower bound on degree, without diagonalizing the transition matrix. -/
theorem no_prime_cycle [NeZero m] [IsCyclotomicExtension {m} ℚ K]
    {A : ℕ → K} {c d : K} (prime : n.Prime) (large : 5 ≤ n) (disjoint : m.Coprime n)
    (r : ∀ i, A i * A (i+1) = c * A i - d)
    (live : A 0 ≠ 0) (moved : A 0 ≠ A 1)
    (last : A n = A 0) (norm : (∏ i ∈ Finset.range n, A i) = 1) : False := by
  let f := algebraMap K (AlgebraicClosure K)
  have step (i : ℕ) : f (A i) * f (A (i+1)) = f c * f (A i) - f d := by
    rw [← map_mul,r,map_sub,map_mul]
  have nz : f (A 0) ≠ 0 := fun h => live (f.injective (h.trans (map_zero f).symm))
  have move : f (A 0) ≠ f (A 1) := fun h => moved (f.injective h)
  have eq : (∏ i ∈ Finset.range n, f (A i)) = 1 := by rw [← map_prod,norm,map_one]
  obtain ⟨z,hz,nz',q⟩ := quadratic_orbit (A := fun i => f (A i))
    prime.pos step nz move (congrArg f last) eq
  exact no_quadratic prime large disjoint hz nz' c d q

/-- There is no square root of two in the conductor 4p field with p odd. -/
theorem no_square_two {p : ℕ} [NeZero (4*p)] [IsCyclotomicExtension {4*p} ℚ K]
    (odd : Odd p) (c : K) (h : c^2 = 2) : False := by
  have pos := NeZero.pos (4*p)
  have root := zeta_spec (4*p) ℚ K
  have four := root.pow pos (Nat.mul_comm 4 p)
  let u := (IsCyclotomicExtension.zeta (4*p) ℚ K)^p
  have sq_u : u^2 = -1 := (four.pow (by decide) (show 4 = 2*2 from rfl)).eq_neg_one_of_two_right
  let z := (1+u)/c
  have sq_z : z^2 = u := by
    have nz : c ≠ 0 := fun e => by rw [e] at h; norm_num at h
    rw [show z = _ from rfl,div_pow,h]
    field_simp
    linear_combination sq_u
  have pow : z^4 = -1 := by rw [show 4 = 2*2 from rfl,pow_mul,sq_z,sq_u]
  have eight : IsPrimitiveRoot z 8 := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    exact orderOf_eq_prime_pow (n := 2) (p := 2)
      (by change z^4 ≠ 1; rw [pow]; norm_num)
      (by change z^(4*2) = 1; rw [pow_mul,pow]; norm_num)
  letI := IsCyclotomicExtension.finiteDimensional {4*p} ℚ K
  have e := IsPrimitiveRoot.lcm_totient_le_finrank root eight
    (cyclotomic.irreducible_rat (Nat.lcm_pos pos (by decide)))
  have cp := Nat.coprime_two_right.mpr odd
  have q : Nat.lcm (4*p) 8 = 8*p := by
    rw [show 8 = 4*2 from rfl,Nat.lcm_mul_left,cp.lcm_eq_mul]
    ring
  rw [q, IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat pos),
    Nat.totient_mul (show Nat.Coprime 8 p from cp.symm.pow_left 3),
    Nat.totient_mul (show Nat.Coprime 4 p from cp.symm.pow_left 2)] at e
  have positive := Nat.totient_pos.mpr (show 0 < p by omega)
  have low := Nat.le_of_mul_le_mul_right e positive
  exact (by decide : ¬ Nat.totient 8 ≤ Nat.totient 4) low

assert_kernel_only no_quadratic
assert_kernel_only no_prime_cycle
assert_kernel_only no_square_two
#print axioms no_prime_cycle
#print axioms no_square_two
end
end TetraStereo.Four.Rotate
