import TetraStereo.Combinatorics.FourLawWOptimal

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n p : ℕ} [NeZero n] {x b : Word n} {f g : Scalar n} {t : ℝ}

variable (K : Projector x)

/-- Every linear direction has exactly known first variation at the
quadratic projection, since multiplication by the margin costs one. -/
theorem slope (hb : b ∈ blocks x) (o : Order raw 1 g) (a : ℝ) :
    scoreAt x b (fun z => K.P b z + a*g z) =
      scoreAt x b (K.P b) + 2*a*g b + a^2 * scoreAt x b g := by
  have d : Order raw 1 (fun z => 1 - missing b z) :=
    ((Order.const _).raise (by decide)).sub (missing_cost b)
  have e := K.rep b hb _ (o.mul d)
  simp only [missing_self,sub_zero,mul_one] at e
  conv_rhs => lhs;rhs;rhs;rw [← e]
  unfold scoreAt dot
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold margin;ring

theorem row_slope (bad : ¬ Wins x) (hb : b ∈ blocks x) (o : Order raw 1 g) (a : ℝ) :
    scoreAt x b (K.P b) + 2*a*g b + a^2 * scoreAt x b g ≤ 0 := by
  rw [← slope K hb o a]
  exact le_of_not_gt fun pos => bad ⟨b,hb,_,(K.cost b).add
    ((Order.const a).mul (o.raise (by decide : 1 ≤ 2))),pos⟩

theorem rank_floor (u : ℝ) :
    (capacity x : ℝ) - spread x u * ((blocks x).card - (capacity x : ℝ)) ≤
      ∑ b ∈ blocks x, scoreAt x b (K.P b) := by
  have proj (b) (hb : b ∈ blocks x) :
      ∑ z ∈ blocks x, K.P b z ^ 2 = K.P b b := by
    change mass x (K.P b) = _
    rw [← dot_self,K.rep b hb _ (K.cost b)]
  have e (b) (hb : b ∈ blocks x) (z) (hz : z ∈ blocks x) :
      ∑ a ∈ blocks x, resid K.P b a * resid K.P z a = resid K.P b z := by
    have m := K.rep b hb _ (K.cost z)
    unfold dot at m
    unfold resid
    simp only [sub_mul,mul_sub,sum_sub_distrib,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,
      sum_ite_eq,if_pos hb,if_pos hz,m]
    simp
  have cost := loss e u
  rw [sum_congr rfl (fun b hb => row_balance hb (proj b hb) (spread x u)),
      sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at cost
  have tr : ∑ b ∈ blocks x, K.P b b = (capacity x : ℝ) := initial K 1
  rw [tr] at cost
  unfold scoreAt
  linarith

variable {r : ℕ} {F : Fin r → Scalar n}
theorem linear_floor (h : Ortho x F) (u : ℝ) :
    (1 - spread x u) * (r : ℝ) ≤ ∑ b ∈ blocks x, scoreAt x b (kernel F b) := by
  have kg (b : Word n) (_ : b ∈ blocks x) (z : Word n) (_ : z ∈ blocks x) :
      ∑ i, F i b * F i z = kernel F b z := rfl
  have h1 := schur univ (fun b i => F i b) kg (base (blocks x))
  have h2 := schur univ (fun b i => F i b) kg h1
  have h3 := schur (Q := fun b z => spread x u - missing b z)
    (univ.erase (0:ZMod n)) (fun b i => raw i b - u)
    (fun b hb z hz => by linarith only [distance hb hz u]) h2
  have pos : 0 ≤ ∑ b ∈ blocks x, ∑ z ∈ blocks x,
      (spread x u - missing b z) * kernel F b z ^ 2 := by
    simpa only [one_mul,mul_one,sq] using h3 (fun _ => 1)
  have a (b z) : margin b (kernel F b) z =
      (1 - spread x u) * kernel F b z ^ 2 +
        (spread x u - missing b z) * kernel F b z ^ 2 := by unfold margin; ring
  simp only [scoreAt,a,sum_add_distrib,← mul_sum,reproduces h,trace h]
  linarith

assert_kernel_only rank_floor
assert_kernel_only linear_floor

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
