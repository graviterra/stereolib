import TetraStereo.Gaussian.PrimaryLaw
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Graviterra — from a linear operator to its primary law

The hypotheses below concern the ranked subspaces and distinguished
polynomial maps only. The concavity of kernel growth, directness of
coprime powers, and the support test by a subquotient are derived.
Conditional ranks on a fixed global carrier may vanish on nonzero pieces.
Only support detection assumes strictness on the distinguished lattice.
-/

noncomputable section
namespace Graviterra.Primary
open Polynomial LinearMap Finset

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

structure Ranked (T : Module.End K V) where
  ok : Submodule K V → Prop
  r : Submodule K V → ℝ
  mono : Monotone r
  bot : r ⊥ = 0
  top : r ⊤ = 1
  sup : ∀ {X Y}, ok X → ok Y → ok (X ⊔ Y)
  modular : ∀ {X Y}, ok X → ok Y → r (X ⊔ Y) + r (X ⊓ Y) = r X + r Y
  kernel : ∀ p : K[X], ok (ker (aeval T p))
  image : ∀ p : K[X], ∀ {X}, ok X → ok (X.map (aeval T p))
  nullity : ∀ p : K[X], ∀ {X}, ok X →
      r X = r (X ⊓ ker (aeval T p)) + r (X.map (aeval T p))

def level (f : Module.End K V) (n : ℕ) := ker (f ^ n)
def lower (f : Module.End K V) (n : ℕ) :=
  level f n ⊔ (level f (n+2)).map f

theorem level_mono (f : Module.End K V) : Monotone (level f) :=
  (LinearMap.iterateKer f).monotone

theorem level_image_le (f : Module.End K V) (n : ℕ) :
    (level f (n+1)).map f ≤ level f n := by
  rintro _ ⟨v, hv, rfl⟩
  change (f ^ (n+1)) v = 0 at hv
  change (f ^ n) (f v) = 0
  rwa [pow_succ, Module.End.mul_apply] at hv

theorem lower_le (f : Module.End K V) (n : ℕ) :
    lower f n ≤ level f (n+1) :=
  sup_le (level_mono f n.le_succ) (level_image_le f (n+1))

theorem level_inter (f : Module.End K V) (n : ℕ) :
    level f n ⊓ (level f (n+2)).map f = (level f (n+1)).map f := by
  refine le_antisymm ?_ (le_inf (level_image_le f n)
    (Submodule.map_mono (level_mono f (Nat.le_succ (n+1)))))
  rintro _ ⟨hx, v, _, rfl⟩
  refine Submodule.mem_map_of_mem ?_
  rw [level, mem_ker, pow_succ, Module.End.mul_apply]
  exact hx

namespace Ranked
variable {T : Module.End K V} (R : Ranked T)

/-- Strictness is appropriate on a faithful global carrier or a positive
measure event restricted to its own subspace. It is optional for a
pointwise rank defined on a fixed global carrier. -/
def Strict : Prop := ∀ {X Y}, R.ok X → R.ok Y → X < Y → R.r X < R.r Y

theorem ok_level (p : K[X]) (n : ℕ) : R.ok (level (aeval T p) n) := by
  simpa only [map_pow, level] using R.kernel (p^n)

theorem ok_lower (p : K[X]) (n : ℕ) : R.ok (lower (aeval T p) n) :=
  R.sup (R.ok_level _ _) (R.image _ (R.ok_level _ _))

theorem map_rank (p : K[X]) (n : ℕ) :
    R.r ((level (aeval T p) (n+1)).map (aeval T p)) =
    R.r (level (aeval T p) (n+1)) - R.r (level (aeval T p) 1) := by
  have h : ker (aeval T p) ≤ level (aeval T p) (n+1) := by
    simpa only [level, pow_one] using
      (level_mono (aeval T p) (show 1 ≤ n+1 by omega))
  have e := R.nullity p (R.ok_level p (n+1))
  rw [inf_eq_right.mpr h] at e
  rw [show level (aeval T p) 1 = ker (aeval T p) by simp [level]]
  linarith

theorem lower_rank (p : K[X]) (n : ℕ) :
    R.r (lower (aeval T p) n) = R.r (level (aeval T p) n) +
      (R.r (level (aeval T p) (n+2)) - R.r (level (aeval T p) (n+1))) := by
  have h := R.modular (R.ok_level p n) (R.image p (R.ok_level p (n+2)))
  rw [level_inter, R.map_rank p n, R.map_rank p (n+1)] at h
  unfold lower
  linarith

def profile (p : K[X]) : Profile where
  w n := R.r (level (aeval T p) n)
  zero := by simpa [level] using R.bot
  mono := R.mono.comp (level_mono _)
  concave n := by
    have h := R.mono (lower_le (aeval T p) n)
    rw [R.lower_rank] at h
    linarith
  bound n := (R.mono (show level (aeval T p) n ≤ ⊤ from le_top)).trans_eq R.top

/-- The weight is the length of the block times the rank of its
primitive quotient. This formula uses actual sums and images. -/
theorem weight_subquotient (p : K[X]) (n : ℕ) :
    (R.profile p).weight n = ((n:ℝ)+1) *
      (R.r (level (aeval T p) (n+1)) - R.r (lower (aeval T p) n)) := by
  rw [R.lower_rank]
  simp only [Profile.weight, Profile.step, profile]
  ring

theorem support_iff (strict : R.Strict) (p : K[X]) (n : ℕ) :
    0 < (R.profile p).weight n ↔ lower (aeval T p) n < level (aeval T p) (n+1) := by
  rw [R.weight_subquotient, mul_pos_iff_of_pos_left (by positivity), sub_pos]
  exact ⟨fun h => lt_of_le_not_ge (lower_le _ _) (fun e => h.not_ge (R.mono e)),
    strict (R.ok_lower p n) (R.ok_level p (n+1))⟩

theorem rank_coprime {p q : K[X]} (h : IsCoprime p q) :
    R.r (ker (aeval T (p*q))) = R.r (ker (aeval T p)) + R.r (ker (aeval T q)) := by
  have e := R.modular (R.kernel p) (R.kernel q)
  rw [sup_ker_aeval_eq_ker_aeval_mul_of_coprime T h,
    (disjoint_ker_aeval_of_isCoprime T h).eq_bot, R.bot, add_zero] at e
  exact e

theorem rank_prod (f : ι → K[X]) (pair : Pairwise fun a b => IsCoprime (f a) (f b))
    (s : Finset ι) :
    R.r (ker (aeval T (∏ i ∈ s, f i))) = ∑ i ∈ s, R.r (ker (aeval T (f i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using R.bot
  | @insert a s ha ih =>
    have h : IsCoprime (f a) (∏ i ∈ s, f i) := by
      exact IsCoprime.prod_right (fun i hi => pair (by rintro rfl; exact ha hi))
    rw [prod_insert ha, sum_insert ha, R.rank_coprime h, ih]

def law (f : ι → K[X]) (pair : Pairwise fun a b => IsCoprime (f a) (f b)) : Law ι where
  primary p := R.profile (f p)
  direct s k := by
    have h := R.rank_prod (fun p => f p ^ k) (fun _ _ h => (pair h).pow) s
    have t := (R.mono (show ker (aeval T (∏ i ∈ s, f i ^ k)) ≤ ⊤ from le_top)).trans_eq R.top
    rw [h] at t
    simpa only [profile, level, map_pow] using t

theorem classified (f : ι → K[X]) (pair : Pairwise fun a b => IsCoprime (f a) (f b))
    (p : ι) (k : ℕ) :
    HasSum (fun i => (R.law f pair).weights.atom p i * share k i)
      (R.r (ker (aeval T (f p ^ k)))) := by
  rw [map_pow]
  exact (R.profile (f p)).recover k

end Ranked
end Graviterra.Primary

#print axioms Graviterra.Primary.Ranked.weight_subquotient
#print axioms Graviterra.Primary.Ranked.support_iff
#print axioms Graviterra.Primary.Ranked.rank_prod
#print axioms Graviterra.Primary.Ranked.classified
