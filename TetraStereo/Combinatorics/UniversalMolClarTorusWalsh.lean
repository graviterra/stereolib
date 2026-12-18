import TetraStereo.Combinatorics.UniversalMolClarTorusSigns

/-! # The sharp orthogonal subfamily

The normalized Walsh characters give 2^h mutually orthogonal real
representatives. Every orthogonal family in this same pure fiber, real
or complex, is bounded by the coefficient-space dimension.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density)
open scoped Matrix
variable {h : ℕ}

theorem inner (a b : Label h → ℂ) :
    form (superpose a) (superpose b) eye = form a b eye := by
  rw [form_eye,form_eye]
  simp only [superpose_apply,map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm,sum_eq_single_of_mem s (mem_univ _)]
  · have e : (∑ x, conj (code s x) * code s x) = 1 := by
      simpa only [Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,Complex.ofReal_one] using
        congrArg Complex.ofReal (code_norm s)
    calc
      _ = conj (a s) * b s * ∑ x, conj (code s x) * code s x := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [e,mul_one]
  intro t _ n
  exact sum_eq_zero fun x _ => by
    rw [code_real,mul_mul_mul_comm,code_disjoint n,mul_zero]

def character (a b : Bool) : ℂ := if a && b then -Dimer.d else Dimer.d

theorem character_sum (a b : Bool) :
    ∑ x, conj (character a x) * character b x = if a = b then 1 else 0 := by
  cases a <;> cases b <;> norm_num [character,Dimer.d_sq]

def walsh (s t : Label h) := ∏ j, character (s j) (t j)

theorem walsh_real (s t : Label h) : conj (walsh s t) = walsh s t := by
  rw [walsh,map_prod]
  apply prod_congr rfl
  intro j _
  unfold character
  split <;> simp

theorem walsh_moduli (s : Label h) : sameModuli (flat h) (walsh s) := by
  intro t
  have e (j : Fin h) : Complex.normSq (character (s j) (t j)) = (2:ℝ)⁻¹ := by
    unfold character
    split <;> simp [Circle.d_norm]
  simp only [walsh,map_prod,e,prod_const,card_univ,Fintype.card_fin,flat_norm,share,inv_pow]

theorem walsh_inner (s t : Label h) :
    form (superpose (walsh s)) (superpose (walsh t)) eye = if s = t then 1 else 0 := by
  rw [inner,form_eye]
  simp only [walsh,map_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j x => conj (character (s j) x) * character (t j) x)]
  simp only [character_sum]
  by_cases e : s = t
  · simp [e]
  obtain ⟨j,m⟩ := Function.ne_iff.mp e
  rw [if_neg e]
  exact prod_eq_zero (mem_univ j) (if_neg m)

theorem walsh_member (s : Label h) :
    density (vector (superpose (walsh s))) ∈ realSet h :=
  ⟨pure_iff.mpr ⟨_,walsh_moduli s,prepared_density _⟩,_,combination_real (walsh_real s),rfl⟩

theorem maximal {J : Type*} [Fintype J] [DecidableEq J] (f : J → State h → ℂ)
    (m : ∀ j, Support.Invariant (f j) ∧ SameZ (vector (uniform h)) (vector (f j)))
    (p : ∀ i j, form (f i) (f j) eye = if i = j then 1 else 0) :
    Fintype.card J ≤ 2^h := by
  choose c _ e using fun j => pure_table.mp (m j)
  let M : Matrix (Label h) J ℂ := Matrix.of fun s i => c i s
  have u : Mᴴ * M = 1 := by
    ext i j
    have b := p i j
    rw [e,e,inner,form_eye] at b
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact b
  have t := (Matrix.rank_mul_le_left Mᴴ M).trans (Matrix.rank_le_card_width Mᴴ)
  rwa [u,Matrix.rank_one,label_count] at t

assert_kernel_only walsh_inner
assert_kernel_only walsh_member
assert_kernel_only maximal
end
end TetraStereo.Clar.Torus
