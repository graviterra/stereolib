import TetraStereo.Gaussian.ProbeSlopes
import TetraStereo.Gaussian.ShearDyadicOrbit

/-!
# Graviterra — projective separation over an arbitrary coefficient field

The slopes attached to two nonzero rational functions agree precisely
when their quotient is constant. The proof uses injectivity of the
cubing orbit for every nonconstant function, including presentations
whose numerator and denominator have equal degree.
-/

noncomputable section
namespace Graviterra.Probe

open Set Function Shear.CubicFunction

variable {V K : Type} [AddCommGroup V] [Field K]
  {P T : AddMonoid.End V} {ρ : RatFunc K →+* AddMonoid.End V}

def Same (a b : RatFunc K) := ∃ c : K, a / b = RatFunc.C c

theorem different : ¬Same (RatFunc.X : RatFunc K) 1 := by
  rintro ⟨c,h⟩
  rw [div_one,← RatFunc.algebraMap_X,← RatFunc.algebraMap_C] at h
  exact Polynomial.X_ne_C c (RatFunc.algebraMap_injective K h)

theorem ratio {a b : RatFunc K} (ha : a ≠ 0) (hb : b ≠ 0) :
    slope (variablePower 1) a = slope (variablePower 1) b ↔ Same a b := by
  rw [slope_iff _ ha hb]
  constructor
  · intro e
    by_contra h
    have nc : Nonconstant (a/b) := fun c hc => h ⟨c,hc⟩
    exact (one_ne_zero : (1:ℕ) ≠ 0) (orbit_injective nc (e.trans (variablePower_zero _).symm))
  rintro ⟨c,h⟩
  rw [h,variablePower_C]

structure Cubic (P T : AddMonoid.End V) (ρ : RatFunc K →+* AddMonoid.End V) : Prop where
  split : Split P T
  pc : ∀ c, P * ρ (RatFunc.C c) = ρ (RatFunc.C c) * P
  tc : ∀ c, T * ρ (RatFunc.C c) = ρ (RatFunc.C c) * T
  px : P * ρ RatFunc.X = ρ RatFunc.X * P
  tx : T * ρ RatFunc.X = ρ RatFunc.X ^ 3 * T

variable (h : Cubic P T ρ)

include h

lemma Cubic.first (a : RatFunc K) (x : V) : P (ρ a x) = ρ a (P x) := by
  have e := transport ρ 0 P h.pc (by simpa using h.px) a
  rw [variablePower_zero] at e
  exact DFunLike.congr_fun e x

lemma Cubic.second (a : RatFunc K) (x : V) :
    T (ρ a x) = ρ (variablePower 1 a) (T x) :=
  DFunLike.congr_fun (transport ρ 1 T h.tc (by simpa using h.tx) a) x

theorem Cubic.image {a : RatFunc K} (ha : a ≠ 0) :
    ρ a '' window P T = line ρ P T (slope (variablePower 1) a) :=
  moved ρ _ h.first h.second ha

theorem Cubic.compare {a b : RatFunc K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Same a b → ρ a '' window P T = ρ b '' window P T) ∧
    (¬Same a b → Complements (ρ a '' window P T) (ρ b '' window P T)) := by
  rw [h.image ha,h.image hb,← ratio ha hb]
  exact ⟨fun e => by rw [e],fun ne => complementary ρ h.first h.split ne⟩

theorem Cubic.test :
    Complements (ρ RatFunc.X '' window P T) (window P T) := by
  have e := (h.compare RatFunc.X_ne_zero one_ne_zero).2 different
  rw [map_one,show (1 : AddMonoid.End V) '' window P T = window P T from image_id _] at e
  exact e

#print axioms different
#print axioms ratio
#print axioms Cubic.image
#print axioms Cubic.compare
#print axioms Cubic.test

end Graviterra.Probe
