import TetraStereo.Gaussian.ScalarRealLines
import Mathlib.Analysis.Convex.Function

/-!
# Graviterra — the real-length defect curve

Take the upper envelope of the nondecreasing affine pieces supplied
by all single-input histories, together with zero. We will identify
this convex function exactly with the measured fractional tests.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History
open Set Function Hat ScalarTerms ScalarTable

variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {K : Set (Unit → Space S)} {n : ℕ} {p : ℝ → ℝ}

def admissible (D : Old (Space S)) (X : Space S →+ Space S) (p : ℝ → ℝ) :=
  p = 0 ∨ ∃ (K : Set (Unit → Space S)) (n : ℕ), (ambient S).alg.has K ∧
    marginal D X K (n+1) ≤ rank K ∧ p = line D X K n

def curve (D : Old (Space S)) (X : Space S →+ Space S) (q : ℝ) : ℝ :=
  sSup {v | ∃ p, admissible D X p ∧ p q = v}

theorem below {q r : ℝ} (h : ∀ p, admissible D X p → p q ≤ r) : curve D X q ≤ r :=
  csSup_le ⟨0,0,.inl rfl,rfl⟩ (by rintro _ ⟨p,hp,rfl⟩; exact h p hp)

theorem affine (hp : admissible D X p) (x y a b : ℝ) (e : a+b = 1) :
    p (a*x+b*y) = a*p x+b*p y := by
  rcases hp with rfl|⟨K,n,_,_,rfl⟩
  · simp
  rw [show b = 1-a by linarith only [e]]
  unfold line
  ring

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (keep : Preserves D X)
include hd cl

theorem gradient (hp : admissible D X p) (x y : ℝ) (h : x ≤ y) :
    p x ≤ p y ∧ p y - p x ≤ y - x := by
  rcases hp with rfl|⟨K,n,hk,le,rfl⟩
  · simpa using h
  have m : 0 ≤ marginal D X K (n+1) :=
    nonneg (ranks S) (fibre_has (hd (old hd cl _ _ _)))
  have a : rank K ≤ 1 := by simpa using bound (ranks S) hk
  rw [← sub_nonneg (a := line D X K n y),difference]
  exact ⟨mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr le),
    mul_le_of_le_one_right (sub_nonneg.mpr h) (by linarith only [a,m])⟩

include keep
theorem low (hp : admissible D X p) : p 1 ≤ 0 := by
  rcases hp with rfl|⟨K,n,hk,_,rfl⟩
  · exact le_rfl
  exact at_one hd cl keep hk _

theorem included (hp : admissible D X p) (q : ℝ) : p q ≤ curve D X q := by
  refine le_csSup ⟨max (q-1) 0,?_⟩ ⟨p,hp,rfl⟩
  rintro _ ⟨f,hf,rfl⟩
  rcases le_total q 1 with h|h
  · exact (gradient hd cl hf q 1 h).1.trans ((low hd cl keep hf).trans (le_max_right _ _))
  exact le_trans (by linarith only [low hd cl keep hf,(gradient hd cl hf 1 q h).2] :
    f q ≤ q-1) (le_max_left _ _)

theorem curve_nonneg (q : ℝ) : 0 ≤ curve D X q :=
  included hd cl keep (p := 0) (.inl rfl) q

theorem monotone : Monotone (curve D X) := by
  intro x y h
  exact below fun _ hp => (gradient hd cl hp _ _ h).1.trans (included hd cl keep hp _)

theorem vanish (x : ℝ) (h : x ≤ 1) : curve D X x = 0 :=
  le_antisymm ((monotone hd cl keep h).trans (below fun _ hp => low hd cl keep hp))
    (curve_nonneg hd cl keep _)

theorem lip (x y : ℝ) (h : x ≤ y) : curve D X y - curve D X x ≤ y-x := by
  apply sub_le_iff_le_add.mpr
  apply below
  intro p hp
  exact (sub_le_iff_le_add.mp (gradient hd cl hp _ _ h).2).trans
    (add_le_add le_rfl (included hd cl keep hp _))

theorem curve_convex : ConvexOn ℝ univ (curve D X) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb e
  simp only [smul_eq_mul]
  apply below
  intro p hp
  rw [affine hp _ _ _ _ e]
  exact add_le_add (mul_le_mul_of_nonneg_left (included hd cl keep hp x) ha)
    (mul_le_mul_of_nonneg_left (included hd cl keep hp y) hb)

theorem minorant (hk : (ambient S).alg.has K) (n : ℕ) {q : ℝ} (h : 1 ≤ q) :
    line D X K n q ≤ curve D X q := by
  rcases le_total (marginal D X K (n+1)) (rank K) with a|a
  · exact included hd cl keep (.inr ⟨K,n,hk,a,rfl⟩) q
  have e := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr a)
  rw [← difference] at e
  exact (sub_nonpos.mp e).trans ((at_one hd cl keep hk n).trans (curve_nonneg hd cl keep _))

#print axioms affine
#print axioms gradient
#print axioms included
#print axioms monotone
#print axioms vanish
#print axioms lip
#print axioms curve_convex
#print axioms minorant

end Graviterra.ScalarIteration.History
end
