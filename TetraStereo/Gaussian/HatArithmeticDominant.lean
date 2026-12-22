import TetraStereo.Gaussian.HatArithmeticCoding
import TetraStereo.Gaussian.HatArithmeticStandard
import TetraStereo.Gaussian.ScalarFractions
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Graviterra — no polynomial cancellation among separated scalar scales

A finite sum has one term of least exponent along the ultrafilter. Divide
by its scalar power and take the standard part. Every other term vanishes,
leaving a nonzero ordinary coefficient. The argument works with all
coefficients in the dyadic fraction field after a common denominator.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Coding

open Filter Function Graviterra.Dyadic

variable {K : Type} [Field K] {u : Ultrafilter ℕ} {N : ℕ → ℕ}
  (P : Precision K u N) (hn : Tendsto N (u : Filter ℕ) atTop)

def scaleWord (N : ℕ → ℕ) (p : Word) := den (score p ∘ N)

include hn in
theorem least (A : Finset Word) (ha : A.Nonempty) :
    ∃ p ∈ A, (∀ᶠ i in u, ∀ q ∈ A, score p (N i) ≤ score q (N i)) ∧
      ∀ q ∈ A, q ≠ p → Tendsto (fun i => score q (N i) - score p (N i)) (u : Filter ℕ) atTop := by
  have h : ∀ᶠ i in u, ∃ p ∈ A, ∀ q ∈ A, score p (N i) ≤ score q (N i) :=
    Eventually.of_forall fun i => A.exists_min_image (fun p => score p (N i)) ha
  obtain ⟨p,hp,he⟩ := (Ultrafilter.eventually_exists_mem_iff (f := u)
    (P := fun p i => ∀ q ∈ A, score p (N i) ≤ score q (N i)) A.finite_toSet).mp h
  refine ⟨p,hp,he,?_⟩
  intro q hq hne
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [he,hn.eventually (gap hne.symm),
    (diverges.comp hn).eventually (eventually_ge_atTop m)] with i hi hg hm
  have hl := hi q hq
  change m ≤ level (N i) at hm
  change m ≤ score q (N i) - score p (N i)
  omega

include hn in
theorem noncancellation (A : Finset Word) (ha : A.Nonempty)
    (a : Word → ℕ → ℤ) (h : ∀ q ∈ A, standardPart u (a q) ≠ 0)
    (units : ∀ q, P.ρ (scaleWord N q) ≠ 0) :
    ∑ q ∈ A, P.ρ (a q) * P.ρ (scaleWord N q) ≠ 0 := by
  classical
  obtain ⟨p,hp,he,ht⟩ := least hn A ha
  let j (q : Word) (i : ℕ) := score q (N i) - score p (N i)
  let b (q : Word) := a q * den (j q)
  have hf : (∑ q ∈ A, P.ρ (a q) * P.ρ (scaleWord N q)) =
      P.ρ (scaleWord N p) * P.ρ (∑ q ∈ A, b q) := by
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [← map_mul,← map_mul]
    apply P.congr
    filter_upwards [he] with i hi
    have hh := hi q hq
    dsimp only [scaleWord,den,b,j,Pi.mul_apply,comp_apply]
    rw [mul_left_comm,← pow_add,Nat.add_sub_of_le hh]
  intro hz
  rw [hf] at hz
  have h0 := (mul_eq_zero.mp hz).resolve_left (units p)
  have hc := (standard_zero u _).mpr (P.standard _ h0)
  have hb : b p = a p := by
    funext i
    simp [b,den,j]
  rw [map_sum,Finset.sum_eq_single_of_mem p hp] at hc
  · exact h p hp (hb ▸ hc)
  intro q hq hne
  apply (standard_zero u _).mpr
  intro m
  filter_upwards [(ht q hq hne).eventually (eventually_ge_atTop m)] with i hi
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _

lemma clear_coefficients (A : Finset Word) (c : Word → Field2) :
    ∃ d : Int2, d ≠ 0 ∧ ∀ p ∈ A, ∃ a : Int2,
      algebraMap Int2 Field2 d * c p = algebraMap Int2 Field2 a := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert p A _ ih =>
    obtain ⟨d,hd,h⟩ := ih
    obtain ⟨a,b,hb,he⟩ := ScalarFractions.ratio (D := Int2) (c p)
    refine ⟨d*b,mul_ne_zero hd hb,?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h'
    · refine ⟨d*a,?_⟩
      rw [map_mul,map_mul,mul_assoc,mul_comm _ (c _),he]
    obtain ⟨a',ha'⟩ := h q h'
    exact ⟨b*a',by rw [map_mul,map_mul,← ha',mul_left_comm,mul_assoc]⟩

def family (s : Stream) := P.ρ (den (exponent s ∘ N))

lemma evaluate_word (p : Word) :
    p.prod (fun s k => family P s ^ k) = P.ρ (scaleWord N p) := by
  unfold Finsupp.prod family
  simp only [← map_pow,← map_prod]
  apply congrArg P.ρ
  funext i
  rw [Finset.prod_apply]
  simp only [Pi.pow_apply,den,comp_apply,scaleWord,score,Finsupp.sum,← pow_mul,Finset.prod_pow_eq_pow_sum]

variable [Algebra Field2 K]

include hn in
theorem independent (units : ∀ p, P.ρ (scaleWord N p) ≠ 0)
    (embed : ∀ a : Int2, ∃ v, standardPart u v = a ∧
      P.ρ v = algebraMap Field2 K (algebraMap Int2 Field2 a)) :
    AlgebraicIndependent Field2 (family P) := by
  classical
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra h
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr h
  obtain ⟨d,hd,hc⟩ := clear_coefficients p.support (fun q => p.coeff q)
  have coeff (q : Word) : ∃ v : ℕ → ℤ, q ∈ p.support →
      standardPart u v ≠ 0 ∧ P.ρ v =
        algebraMap Field2 K (algebraMap Int2 Field2 d * p.coeff q) := by
    by_cases e : q ∈ p.support
    · obtain ⟨a,ha⟩ := hc q e
      obtain ⟨v,hv,he⟩ := embed a
      refine ⟨v,fun _ => ⟨?_,?_⟩⟩
      · rw [hv]
        intro h0
        rw [h0,map_zero] at ha
        exact (mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective Int2 Field2)).mpr hd)
          (MvPolynomial.mem_support_iff.mp e)) ha
      rw [he,ha]
    exact ⟨0,fun he => (e he).elim⟩
  choose v hv using coeff
  apply noncancellation P hn p.support hne v (fun q hq => (hv q hq).1) units
  rw [p.as_sum,map_sum] at hp
  have he := congrArg (fun z => algebraMap Field2 K (algebraMap Int2 Field2 d) * z) hp
  dsimp only at he
  rw [Finset.mul_sum,mul_zero] at he
  refine (Finset.sum_congr rfl ?_).trans he
  intro q hq
  rw [MvPolynomial.aeval_monomial,evaluate_word,(hv q hq).2,map_mul,mul_assoc]

#print axioms least
#print axioms noncancellation
#print axioms evaluate_word
#print axioms independent

end Graviterra.Hat.Arithmetic.Coding
