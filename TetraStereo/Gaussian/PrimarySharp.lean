import TetraStereo.Gaussian.PrimaryReadout
import TetraStereo.Gaussian.PrimaryBudget

/-!
# Graviterra — from a projected pencil to the sharp primary test bound

The readout hypotheses are rank-nullity, powers of spaces, a unary
coefficient rank bound and output arity. For every polynomial law D the
weighted comparison with the generic readout is bounded by the h largest
slopes. The theorem also applies to two compression systems whose rank
difference computes the observed value.
-/

noncomputable section
namespace Graviterra.Primary.Chain
open Polynomial LinearMap Finset

variable {K V W E ι : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup E] [Module K E]
  {A J : V →ₗ[K] W} {Z : Submodule K V} {H : V →ₗ[K] E}
  {R : Ranks A J} {a : ℕ}

def deg (f : ι → Sample K) (i : ι) := (f i).n + 1

omit [Infinite K] in
theorem deg_pos (f : ι → Sample K) (i : ι) : 0 < deg f i := Nat.succ_pos _

namespace Readout
variable (T : Readout R Z H a) (f : ι → Sample K)
  (pair : Pairwise fun i j => IsCoprime (f i).p (f j).p)
include T pair

theorem clip (p : ι) (k : ℕ) :
    |R.profile f (small Z H) Z p k - R.genericRead (small Z H) Z| ≤
      clipped a (deg f p) k (R.cost f (small Z H) Z p) := by
  apply le_min
  · obtain ⟨hn,hb⟩ := T.bounds f p k
    obtain ⟨gn,gb⟩ := T.generic_bounds
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ gn).trans hb, (sub_le_self _ hn).trans gb⟩
  have h := R.cost_le f pair T.inside T.ok inf_le_left p k
  unfold deg
  rw [Nat.cast_add,Nat.cast_one,le_div_iff₀ (by positivity),mul_comm]
  exact h

variable [DecidableEq ι] [Nonempty ι]
theorem sharp (D : Law ι) (ha : 0 < a) (m : Multiset ι)
    (top : (D.prices (deg f) a (deg_pos f)).Top m)
    (cost : R.u (Z.map J) ≤ m.card) :
    |D.mean (R.genericRead (small Z H) Z) (R.profile f (small Z H) Z) -
      R.genericRead (small Z H) Z| ≤ Prices.payoff (D.gain (deg f) a) m := by
  exact D.budget (deg f) (deg_pos f) ha m top
    (R.cost_nonneg f pair T.inside T.ok inf_le_left)
    (fun s => (R.shared_budget f pair T.inside T.ok inf_le_left s).trans cost)
    (T.clip f pair)

theorem systems (D : Law ι) (ha : 0 < a) (m : Multiset ι)
    (top : (D.prices (deg f) a (deg_pos f)).Top m)
    (cost : R.u (Z.map J) ≤ m.card)
    {s t : ℝ} {P Q : ι → ℕ → ℝ}
    (S : D.System s P) (U : D.System t Q)
    (comp : ∀ i k, P i k - Q i k = R.profile f (small Z H) Z i k)
    (gen : s - t = R.genericRead (small Z H) Z) :
    |S.rank - U.rank - (s-t)| ≤ Prices.payoff (D.gain (deg f) a) m := by
  have e : (fun i k => P i k - Q i k) = R.profile f (small Z H) Z :=
    funext fun i => funext (comp i)
  rw [S.difference U,e,gen]
  exact T.sharp f pair D ha m top cost

end Readout
end Graviterra.Primary.Chain

#print axioms Graviterra.Primary.Chain.Readout.clip
#print axioms Graviterra.Primary.Chain.Readout.sharp
#print axioms Graviterra.Primary.Chain.Readout.systems
