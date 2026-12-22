import TetraStereo.Gaussian.ScalarCubic
import TetraStereo.Gaussian.ShearFrames

/-!
# Graviterra — cubic exchange on the original exterior arithmetic space

The finite stages are the eight-dimensional exterior slots with the
original 2N⁴ scaling and any nonempty finite set of frame components.
The theorem works over any free ultrafilter and any separable old diagram
preserved by the two displayed maps. We also prove that a conjugator
to an ordinary scalar cannot preserve the full arithmetic table.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Hat Shear ScalarTerms ScalarTable Cubic Cardinal
open scoped Cardinal

lemma stage_exponent (N m : ℕ) (x : Stage N m) : (2^N : ℕ) • x = 0 := by
  induction m with
  | zero =>
    have e (y : ZMod (2^N)) : (2^N : ℕ) • y = 0 := by
      rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    exact e x
  | succ m ih =>
    exact Prod.ext (Prod.ext (Prod.ext (ih _) (ih _)) (Prod.ext (ih _) (ih _)))
      (Prod.ext (Prod.ext (ih _) (ih _)) (Prod.ext (ih _) (ih _)))

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop)

abbrev model := gaussian I u hu
abbrev V := Space (model I u hu)

def dyadic : Dyadic.Alphabet (model I u hu) where
  depth := depth
  exponent n := by
    apply AddMonoidHom.ext
    intro x
    exact funext fun i => stage_exponent (depth n) (slots n) (x i)
  good := regular_int _ _ (regular I u hu)

def action := Dyadic.ordinary (dyadic I u hu)
def scalars : Module ℚ (V I u hu) := rational _ (dyadic I u hu).good

theorem shear_not_central :
    ∃ x, cuber I u hu (shear I u hu x) ≠ shear I u hu (cuber I u hu x) := by
  let S := model I u hu
  letI : Nontrivial (Space S) := Cardinal.one_lt_iff_nontrivial.mp (by
    rw [card_space]
    exact one_lt_aleph0.trans aleph0_lt_continuum)
  obtain ⟨x,hx⟩ := exists_ne (0 : Space S)
  have eq := DFunLike.congr_fun (cuber_shear I u hu) x
  have hf := mixed_family (dyadic I u hu) _ (regular I u hu)
  have neq : (Sum.inr 1 : ℕ ⊕ ℕ) ≠ .inr 0 := by decide
  refine ⟨x,fun h => hx ?_⟩
  have big : (shear I u hu ^ 3) (cuber I u hu x) = shear I u hu (cuber I u hu x) :=
    eq.symm.trans h
  have small : cuber I u hu x = 0 := by
    apply hf.sep _ _ neq
    change (shear I u hu ^ (3^1)) (cuber I u hu x) =
      (shear I u hu ^ (3^0)) (cuber I u hu x)
    simpa using big
  exact (cuber_bijective I u hu).1 (small.trans (cuber I u hu).map_zero.symm)

def arithmeticOperators : Set (V I u hu → V I u hu) :=
  {T | (ambient (model I u hu)).alg.has (ScalarTerms.graph T)}

theorem obstruction (c : Dyadic.Field2) (g : V I u hu ≃ V I u hu)
    (conj : ∀ x, g (shear I u hu x) = action I u hu c (g x)) :
    ¬ ∀ T ∈ arithmeticOperators I u hu, g ∘ T ∘ g.symm ∈ arithmeticOperators I u hu :=
  ScalarExchange.obstruction (arithmeticOperators I u hu) (shear I u hu)
    (action I u hu c) (cuber I u hu) g (shear_not_central I u hu)
    (has_graph _ (stageCube I u hu))
    (fun _ ht x => (Dyadic.ordinary_central (dyadic I u hu) c ht x).symm) conj

theorem exchange [Module ℚ (V I u hu)] (D : Old (V I u hu))
    (old : InAmbient (ambient (model I u hu)) D)
    (sep : ScalarTable.Dense (ranked (model I u hu)) D)
    (lin : WithLinear D ℚ)
    (keep : Preserves D (shear I u hu)) (over : Preserves D (cuber I u hu)) :
    ∃ bad : Set Dyadic.Field2, bad.Countable ∧ ∀ c ∉ bad,
      ScalarTable.Conjugate ℚ D (shear I u hu) (action I u hu c) ∧
      ScalarTable.Swap ℚ D (shear I u hu) (action I u hu c) := by
  have h := setup (dyadic I u hu) _ _ old (regular I u hu) (cuber_bijective I u hu)
    (cuber_shear I u hu) keep over
  have result := direct h ℚ sep lin aleph0_lt_continuum (space_sum (model I u hu))
  have e : Cubic.orbit (shear I u hu) 0 = shear I u hu := by simp [Cubic.orbit]
  change ∃ bad : Set Dyadic.Field2, bad.Countable ∧ ∀ c ∉ bad,
      ScalarTable.Conjugate ℚ D (Cubic.orbit (shear I u hu) 0) (action I u hu c) ∧
      ScalarTable.Swap ℚ D (Cubic.orbit (shear I u hu) 0) (action I u hu c) at result
  rwa [e] at result

#print axioms dyadic
#print axioms shear_not_central
#print axioms obstruction
#print axioms exchange

end Graviterra.Gaussian
end
