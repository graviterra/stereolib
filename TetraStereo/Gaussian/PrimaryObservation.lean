import TetraStereo.Gaussian.PrimaryExhaustion
import TetraStereo.Gaussian.PrimarySharp

/-!
# Graviterra — the primary law of a projected operator comparison

Compress the images on the full source and the kernel of the readout.
Their complementary difference is the observed rank. Its coefficients
are exactly the normalized projected companion nullities. Both residual
terms are computed using the independent-list argument. This avoids any
assumption identifying the generic term or bounding an omitted tail.
-/

noncomputable section
namespace Graviterra.Primary
open LinearMap Polynomial

namespace Law.System
variable {ι : Type*} {D : Law ι} {g g' : ℝ} {f f' : ι → ℕ → ℝ}
  (S : D.System g f) (T : D.System g' f')

theorem complement (c : ℝ) : c - (S.rank - T.rank) =
    D.mean (c - (g - g')) (fun p i => c - (f p i - f' p i)) := by
  have e (p : ι) : (∑' i, D.weights.atom p i * (c - (f p i - f' p i))) =
      D.weights.mass p * c -
        ((∑' i, D.weights.atom p i * f p i) - ∑' i, D.weights.atom p i * f' p i) := by
    simp_rw [mul_sub]
    rw [((D.weights.series p).mul_right c).tsum_sub ((S.inner_series p).sub (T.inner_series p)),
      (S.inner_series p).tsum_sub (T.inner_series p),tsum_mul_right]
    rfl
  rw [S.rank_eq,T.rank_eq]
  unfold mean
  simp_rw [e]
  rw [(D.weights.mass_series.mul_right c).tsum_sub (S.outer_series.sub T.outer_series),
    S.outer_series.tsum_sub T.outer_series,tsum_mul_right,Weights.generic]
  ring

end Law.System

namespace Chain
variable {K V W E ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup E] [Module K E]
  {A J : V →ₗ[K] W} {Z G : Submodule K V} {H : V →ₗ[K] E} {T : Module.End K V}
  {R : Ranks A J} {a h : ℕ} {D : Law ι} {f : ι → Sample K}

def Ranks.sample (R : Ranks A J) (f : ι → Sample K) (Z : Submodule K V)
    (i : ι) (k : ℕ) :=
  let b := powSample (f i) k
  R.outputs (b.n+1) (image A J Z b.p b.n) / ((b.n:ℝ)+1)

theorem Ranks.sample_eq (ok : R.good Z) {Y : Submodule K V} (ok' : R.good Y)
    (f : ι → Sample K) (i : ι) (k : ℕ) :
    R.r Z - R.r Y - (R.sample f Z i k - R.sample f Y i k) = R.profile f Y Z i k := by
  rw [profile, ← size_pow]
  let b := powSample (f i) k
  change R.r Z - R.r Y - (R.outputs (b.n+1) (image A J Z b.p b.n) / ((b.n:ℝ)+1) -
    R.outputs (b.n+1) (image A J Y b.p b.n) / ((b.n:ℝ)+1)) =
    R.projected Y Z b / ((b.n:ℝ)+1)
  rw [← sub_div,eq_div_iff (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity),projected]
  linarith only [R.nullity ok b.p b.n,R.nullity ok' b.p b.n]

structure Observation (R : Ranks A J) (Z G : Submodule K V) (H : V →ₗ[K] E)
    (T : Module.End K V) (D : Law ι) (f : ι → Sample K) (a h : ℕ) where
  read : Readout R Z H a
  cost : R.u (Z.map J) ≤ h
  full : Exhaustion R Z G T D (R.sample f Z)
  cut : Exhaustion R (small Z H) G T D (R.sample f (small Z H))
  r : Submodule K E → ℝ
  nullity : let Y := roots A J T Z
            R.r Y = R.r (Y ⊓ ker H) + r (Y.map H)

namespace Observation
variable (O : Observation R Z G H T D f a h)

def value := O.r ((roots A J T Z).map H)

theorem value_eq : O.value = D.mean (R.genericRead (small Z H) Z)
    (R.profile f (small Z H) Z) := by
  have v := O.nullity
  dsimp only at v
  have e : roots A J T Z ⊓ ker H = roots A J T (small Z H) := by
    rw [roots,roots,small,inf_right_comm]
  rw [e] at v
  have y := O.full.system.complement O.cut.system (R.r Z - R.r (small Z H))
  have eqg : R.r Z - R.r (small Z H) -
      ((R.r Z - R.generic Z) - (R.r (small Z H) - R.generic (small Z H))) =
      R.genericRead (small Z H) Z := by unfold Ranks.genericRead; ring
  have eqf : (fun i k => R.r Z - R.r (small Z H) -
      (R.sample f Z i k - R.sample f (small Z H) i k)) = R.profile f (small Z H) Z :=
    funext fun i => funext (R.sample_eq O.read.ok O.read.inside f i)
  rw [eqg,eqf] at y
  rw [← y,value]
  change _ = R.r Z - R.r (small Z H) -
    (R.u (Z.map (tested A J T)) - R.u ((small Z H).map (tested A J T)))
  linarith only [v,O.full.total,O.cut.total]

theorem sharp [Infinite K] [DecidableEq ι] [Nonempty ι]
    (pair : Pairwise fun i j => IsCoprime (f i).p (f j).p) (ha : 0 < a)
    (m : Multiset ι) (size : m.card = h) (top : (D.prices (deg f) a (deg_pos f)).Top m) :
    |O.value - R.genericRead (small Z H) Z| ≤ Prices.payoff (D.gain (deg f) a) m := by
  rw [O.value_eq]
  exact O.read.sharp f pair D ha m top (by rw [size]; exact O.cost)

end Observation
end Chain
end Graviterra.Primary

#print axioms Graviterra.Primary.Law.System.complement
#print axioms Graviterra.Primary.Chain.Ranks.sample_eq
#print axioms Graviterra.Primary.Chain.Observation.value_eq
#print axioms Graviterra.Primary.Chain.Observation.sharp
