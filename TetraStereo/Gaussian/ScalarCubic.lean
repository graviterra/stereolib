import TetraStereo.Gaussian.ScalarOrdinary
import TetraStereo.Gaussian.ScalarDirect

/-!
# Graviterra — cubic transport gives the required orbit and separation

The old comparisons are the natural numbers in the dyadic field. They
and the powers with exponents 3^i are evaluations of distinct integral
polynomials. We derive all hypotheses about the orbit from one cubic
identity, injectivity at nonzero polynomials, and preservation of the old
predicates by the two concrete operators.
-/

noncomputable section
namespace Graviterra.Cubic

open Function Polynomial Hat ScalarTable ScalarTerms Dyadic Cardinal
open scoped Cardinal

variable {S : Hat.System}
abbrev End (S : Hat.System) := AddMonoid.End (Space S)

def q (n : ℕ) : Field2 := algebraMap Int2 Field2 (n : Int2)

theorem q_inj : Injective q :=
  (IsFractionRing.injective Int2 Field2).comp Nat.cast_injective

theorem q_scalar (B : Alphabet S) (n : ℕ) : ordinary B (q n) = n := by
  rw [q,ordinary_base,map_natCast]

def orbit (X : End S) (i : ℕ) : End S := X ^ (3^i)

def symbol : ℕ ⊕ ℕ → ℤ[X]
  | .inl n => n
  | .inr i => X ^ (3^i)

theorem symbol_inj : Injective symbol := by
  have ne (n i : ℕ) : symbol (.inl n) ≠ symbol (.inr i) := by
    intro h
    have e := congrArg natDegree h
    simp only [symbol,natDegree_natCast,natDegree_X_pow] at e
    exact (pow_ne_zero i (by decide : (3 : ℕ) ≠ 0)) e.symm
  rintro (n|i) (m|j) h
  · exact congrArg Sum.inl (Nat.cast_injective (R := ℤ[X]) h)
  · exact (ne n j h).elim
  · exact (ne m i h.symm).elim
  have e := congrArg natDegree h
  simp only [symbol,natDegree_X_pow] at e
  exact congrArg Sum.inr ((pow_right_strictMono₀ (by decide : (1:ℕ) < 3)).injective e)

variable (B : Alphabet S) (T L : Operators S)

theorem mixture (a : ℕ ⊕ ℕ) :
    mix (ordinary B) q (orbit (liftEnd S T)) a = aeval (liftEnd S T) (symbol a) := by
  cases a with
  | inl n =>
    change ordinary B (q n) = aeval _ (n : ℤ[X])
    rw [q_scalar,map_natCast]
  | inr i =>
    change (liftEnd S T) ^ (3^i) = aeval _ ((X : ℤ[X]) ^ (3^i))
    rw [map_pow,aeval_X]

theorem mixed_family (reg : Regular S T) :
    Family (ambient S) (mix (ordinary B) q (orbit (liftEnd S T))) where
  has a := by
    rw [mixture,liftEnd_aeval]
    exact has_graph S _
  commute a b x := by
    rw [mixture,mixture]
    have e := congrArg (aeval (liftEnd S T)) (mul_comm (symbol a) (symbol b))
    rw [map_mul,map_mul] at e
    exact DFunLike.congr_fun e x
  sep a b h x he := by
    have hinj := (regular_bijective S T reg (symbol a - symbol b)
      (sub_ne_zero.mpr (symbol_inj.ne h))).1
    rw [mixture,mixture] at he
    apply hinj
    rw [(aeval (liftEnd S T) (symbol a - symbol b)).map_zero,map_sub]
    exact sub_eq_zero.mpr he

theorem powers_graph (i : ℕ) :
    (ambient S).alg.has (ScalarTerms.graph ((liftEnd S T)^i : End S)) := by
  rw [← map_pow]
  exact has_graph S _

theorem preserve_powers {D : Old (Space S)} {X : End S}
    (h : Preserves D X) (i : ℕ) : Preserves D (X^i : End S) := by
  induction i with
  | zero =>
    rw [pow_zero]
    exact fun {_} [_] {_} _ _ hu => hu
  | succ i ih =>
    rw [pow_succ']
    exact fun {_} [_] {_} hp u hu => h hp _ (ih hp u hu)

theorem cube_iter {A : Type} [Monoid A] (u l : A) (cube : l*u = u^3*l) (i : ℕ) :
    l^i * u = u^(3^i) * l^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : SemiconjBy l u (u^3) := cube
    have e : l * u^(3^i) = (u^3)^(3^i) * l := h.pow_right _
    rw [pow_succ' l,mul_assoc,ih,← mul_assoc,e,mul_assoc,← pow_mul,pow_succ' 3]

theorem setup {D : Old (Space S)} (old : InAmbient (ambient S) D)
    (reg : Regular S T) (bij : Bijective (liftEnd S L))
    (cube : liftEnd S L * liftEnd S T = (liftEnd S T)^3 * liftEnd S L)
    (keep : Preserves D (liftEnd S T)) (over : Preserves D (liftEnd S L)) :
    Setup (ambient S) D (ordinary B) q (orbit (liftEnd S T)) where
  ranks := ranks S
  old := old
  inj := q_inj
  ordinary := ordinary_family B
  joint := mixed_family B T reg
  commute c i := ordinary_central B c (powers_graph T (3^i))
  keepC c := fun {_} [_] {_} hp => ordinary_preserves B c (old hp)
  keepU i := preserve_powers keep (3^i)
  orbit := by
    intro i
    have bi : Bijective ((liftEnd S L)^i : End S) := bij_end ((unit_end _ bij).pow i)
    refine ⟨AddEquiv.ofBijective _ bi,powers_graph L i,preserve_powers over i,?_,?_⟩
    · have e : orbit (liftEnd S T) 0 = liftEnd S T := by simp [orbit]
      rw [e]
      exact fun x => DFunLike.congr_fun (cube_iter (liftEnd S T) (liftEnd S L) cube i) x
    intro c x
    exact (ordinary_central B c (powers_graph L i) x).symm

#print axioms symbol_inj
#print axioms mixed_family
#print axioms cube_iter
#print axioms setup

end Graviterra.Cubic
end
