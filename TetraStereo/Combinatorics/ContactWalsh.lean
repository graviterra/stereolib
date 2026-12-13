import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # Reassigning Walsh phases on the binary cube

A binary phase respecting pair-sum coincidences on the Walsh supports
induces a second phase on their sumset. Rephasing a product by this
second phase is the product of the rephased factors. This both
preserves signs and determines the new reading of each labelled pair.
-/

namespace TetraStereo.Combinatorics.ContactWalsh

open Finset
open scoped Classical
noncomputable section

abbrev Cube (I : Type*) := I → ZMod 2

variable {I J : Type*} [Fintype I]

def phase (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

private theorem phase_add (x y : ZMod 2) : phase (x+y) = phase x * phase y := by
  have bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  rcases bit x with rfl | rfl <;> rcases bit y with rfl | rfl <;> simp [phase,two]

omit [Fintype I] in
private theorem twice (x : Cube I) : x+x = 0 := by
  funext i
  exact (show ∀ a : ZMod 2, a+a = 0 by decide) _

def char (b x : Cube I) := phase (∑ i, b i * x i)

theorem char_mul (a b x : Cube I) : char a x * char b x = char (a+b) x := by
  simp only [char,Pi.add_apply,add_mul,sum_add_distrib,phase_add]

private theorem char_symm (a b : Cube I) : char a b = char b a := by
  simp only [char,mul_comm]

private theorem char_zero (x : Cube I) : char 0 x = 1 := by simp [char,phase]

/-- A single coordinate translation negates every term of a nontrivial
character sum. -/
theorem orthogonal (b : Cube I) (nz : b ≠ 0) : ∑ x, char b x = 0 := by
  have active : ∃ i, b i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  obtain ⟨i,hi⟩ := active
  let t : Cube I := fun j => if i = j then 1 else 0
  have ht : char b t = -1 := by simp [char,t,mul_ite,phase,hi]
  have shift (x) : char b (x+t) = -char b x := by
    rw [char_symm,← char_mul,char_symm x,char_symm t,ht,mul_neg_one]
  have h : (∑ x, char b (x+t)) = ∑ x, char b x :=
    Fintype.sum_equiv (Equiv.addRight t) _ (char b) fun _ => rfl
  simp only [shift,sum_neg_distrib] at h
  exact neg_eq_self.mp h

theorem orthogonality (a b : Cube I) :
    (∑ x, char a x * char b x) = if a = b then (Fintype.card (Cube I) : ℝ) else 0 := by
  simp only [char_mul]
  split
  · subst b
    simp [twice,char_zero]
  · rename_i ne
    exact orthogonal _ (fun e => ne (add_right_cancel (e.trans (twice b).symm)))

def coeff (b : Cube I) : (Cube I → ℝ) →ₗ[ℝ] ℝ :=
  (Fintype.card (Cube I) : ℝ)⁻¹ • ∑ x, char b x • LinearMap.proj x

theorem coeff_apply (b : Cube I) (f : Cube I → ℝ) :
    coeff b f = (Fintype.card (Cube I) : ℝ)⁻¹ * ∑ x, char b x * f x := by
  simp [coeff,LinearMap.sum_apply]

private theorem nonzero : (Fintype.card (Cube I) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem coeff_char (a b : Cube I) : coeff a (char b) = if a = b then 1 else 0 := by
  rw [coeff_apply,orthogonality]
  split
  · exact inv_mul_cancel₀ nonzero
  · exact mul_zero _

/-- Walsh inversion with counting measure and normalized coefficients. -/
theorem inversion (f : Cube I → ℝ) : (∑ b, coeff b f • char b) = f := by
  funext x
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,coeff_apply,mul_assoc,← mul_sum]
  have expand (b : Cube I) : (∑ y, char b y * f y) * char b x =
      ∑ y, (char x b * char y b) * f y := by
    rw [sum_mul]
    apply sum_congr rfl
    intro y _
    rw [char_symm b y,char_symm b x]
    ring
  simp only [expand]
  rw [sum_comm]
  simp only [← sum_mul,orthogonality,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  rw [← mul_assoc,inv_mul_cancel₀ nonzero,one_mul]

def evaluate (τ : Cube I → ZMod 2) : (Cube I → ℝ) →ₗ[ℝ] ℝ :=
  ∑ b, phase (τ b) • coeff b

theorem eval_apply (τ : Cube I → ZMod 2) (f : Cube I → ℝ) :
    evaluate τ f = ∑ b, phase (τ b) * coeff b f := by
  simp [evaluate,LinearMap.sum_apply]

theorem eval_char (τ : Cube I → ZMod 2) (b : Cube I) :
    evaluate τ (char b) = phase (τ b) := by
  simp [eval_apply,coeff_char,mul_ite]

def Respects (B : Set (Cube I)) (τ : Cube I → ZMod 2) :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a+b = c+d → τ a + τ b = τ c + τ d

def Supported (B : Set (Cube I)) (f : Cube I → ℝ) := ∀ b, coeff b f ≠ 0 → b ∈ B

variable {B : Set (Cube I)} {τ ψ : Cube I → ZMod 2} {f g : Cube I → ℝ}

omit [Fintype I] in
/-- Only the values on the sumset matter. The value at zero can be
fixed to zero even when the support set is empty. -/
theorem sumset_phase (good : Respects B τ) :
    ∃ ψ : Cube I → ZMod 2, ψ 0 = 0 ∧
      ∀ a ∈ B, ∀ b ∈ B, ψ (a+b) = τ a + τ b := by
  have step (c : Cube I) :
      ∃ z : ZMod 2, (c = 0 → z = 0) ∧ ∀ a ∈ B, ∀ b ∈ B, a+b = c → z = τ a + τ b := by
    by_cases existsPair : ∃ a ∈ B, ∃ b ∈ B, a+b = c
    · obtain ⟨x,hx,y,hy,rfl⟩ := existsPair
      refine ⟨τ x + τ y,?_,fun a ha b hb eq => good x hx y hy a ha b hb eq.symm⟩
      intro eq
      have e : x = y := add_right_cancel (eq.trans (twice y).symm)
      rw [e]
      exact (show ∀ z : ZMod 2, z+z = 0 by decide) _
    · exact ⟨0,fun _ => rfl,fun a ha b hb eq => (existsPair ⟨a,ha,b,hb,eq⟩).elim⟩
  choose ψ h using step
  exact ⟨ψ,(h 0).1 rfl,fun a ha b hb => (h _).2 a ha b hb rfl⟩

private theorem multiply (a b : Cube I) (c d : ℝ) :
    (c • char a) * (d • char b) = (c*d) • char (a+b) := by
  funext x
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,← char_mul]
  ring

/-- Reassignment is multiplicative across supported functions if the
product uses the induced phase on the sumset. -/
theorem product (pairs : ∀ a ∈ B, ∀ b ∈ B, ψ (a+b) = τ a + τ b)
    (hf : Supported B f) (hg : Supported B g) :
    evaluate τ f * evaluate τ g = evaluate ψ (f*g) := by
  conv_rhs => rw [← inversion f,← inversion g,sum_mul,map_sum]
  rw [eval_apply,eval_apply,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum,mul_sum,map_sum]
  apply sum_congr rfl
  intro b _
  rw [multiply,map_smul,eval_char,smul_eq_mul]
  by_cases h : coeff a f = 0
  · simp [h]
  by_cases k : coeff b g = 0
  · simp [k]
  rw [pairs a (hf a h) b (hg b k),phase_add]
  ring

def Sign (x : ℝ) := x = 1 ∨ x = -1

theorem sign_preserved (good : Respects B τ) (hf : Supported B f)
    (signs : ∀ x, Sign (f x)) : Sign (evaluate τ f) := by
  obtain ⟨ψ,z,pairs⟩ := sumset_phase good
  have square : f*f = char 0 := by
    funext x
    rw [Pi.mul_apply,char_zero]
    rcases signs x with h | h <;> simp [h]
  have eq := product pairs hf hf
  rw [square,eval_char,z,show phase 0 = 1 by simp [phase]] at eq
  have zero : (evaluate τ f - 1) * (evaluate τ f + 1) = 0 := by
    rw [show ∀ y : ℝ, (y-1)*(y+1) = y*y-1 by intro y; ring,eq,sub_self]
  exact (mul_eq_zero.mp zero).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

theorem nonempty_support (signs : ∀ x, Sign (f x)) : ∃ b, coeff b f ≠ 0 := by
  by_contra! none
  have eq := inversion f
  simp only [none,zero_smul,sum_const_zero] at eq
  have h : f 0 = 0 := congrFun eq.symm 0
  rcases signs 0 with e | e <;> simp [h] at e

/-- A pair reading given by the character at l shifts the spectrum by l. -/
theorem shift (l : Cube I) (rel : ∀ x, g x = char l x * f x) (b : Cube I) :
    coeff (b+l) g = coeff b f := by
  rw [coeff_apply,coeff_apply]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [rel,← mul_assoc,char_mul,add_assoc,twice,add_zero]

/-- Any nonzero Fourier coefficient of the first selector can be used
to read the new pair sign. -/
theorem reading (good : Respects B τ) (hf : Supported B f) (hg : Supported B g)
    (signs : ∀ x, Sign (f x)) (l : Cube I) (rel : ∀ x, g x = char l x * f x)
    (b : Cube I) (nz : coeff b f ≠ 0) :
    evaluate τ f * evaluate τ g = phase (τ b + τ (b+l)) := by
  obtain ⟨ψ,_,pairs⟩ := sumset_phase good
  have eq : f*g = char l := by
    funext x
    rw [Pi.mul_apply,rel]
    rcases signs x with e | e <;> simp [e]
  have nz' : coeff (b+l) g ≠ 0 := by rwa [shift l rel]
  have h := pairs b (hf b nz) (b+l) (hg _ nz')
  rw [← add_assoc,twice,zero_add] at h
  rw [product pairs hf hg,eq,eval_char,h]

/-- A fixed affine offset can be absorbed by the second sign. -/
theorem affine_reading (good : Respects B τ) (hf : Supported B f) (hg : Supported B g)
    (signs : ∀ x, Sign (f x)) (l : Cube I) (e : ZMod 2)
    (rel : ∀ x, g x = phase e * (char l x * f x))
    (b : Cube I) (nz : coeff b f ≠ 0) :
    b ∈ B ∧ b+l ∈ B ∧ evaluate τ f * evaluate τ g = phase (e + (τ b + τ (b+l))) := by
  let g' := phase e • g
  have same : ∀ x, g' x = char l x * f x := by
    intro x
    rw [show g' x = phase e * g x from rfl,rel,← mul_assoc,← phase_add]
    rw [(show ∀ a : ZMod 2, a+a = 0 by decide) e]
    simp [phase]
  have support : Supported B g' := by
    intro a ha
    apply hg
    intro zero
    exact ha (by simp [g',map_smul,zero])
  have n : coeff (b+l) g' ≠ 0 := by rwa [shift l same]
  refine ⟨hf b nz,support _ n,?_⟩
  rw [phase_add,← reading good hf support signs l same b nz]
  rw [show g' = phase e • g from rfl,map_smul,smul_eq_mul,mul_left_comm (phase e),
    ← mul_assoc (phase e),← phase_add,(show ∀ a : ZMod 2, a+a = 0 by decide) e]
  simp [phase]

def spectrum (F : J → Cube I → ℝ) : Set (Cube I) := {b | ∃ j, coeff b (F j) ≠ 0}

private theorem supported (F : J → Cube I → ℝ) (j : J) : Supported (spectrum F) (F j) :=
  fun _ h => ⟨j,h⟩

omit [Fintype I] in
/-- Any linear evaluation preserves all pointwise homogeneous balances,
including those involving hidden signs. -/
theorem balance [Fintype J] (F : J → Cube I → ℝ) (a : J → ℝ)
    (zero : ∀ x, ∑ j, a j * F j x = 0) (T : (Cube I → ℝ) →ₗ[ℝ] ℝ) :
    ∑ j, a j * T (F j) = 0 := by
  have eq : (∑ j, a j • F j) = 0 := by
    funext x
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact zero x
  simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg T eq

/-- One common reassignment handles every linear balance and every
labelled pair at once. Indices without a designated partner can be
used as hidden signs. Only the phase values on the union of the
Walsh supports enter the reported bits. -/
theorem rephase [Fintype J] (F : J → Cube I → ℝ) (signs : ∀ j x, Sign (F j x))
    (good : Respects (spectrum F) τ) :
    let s := fun j => ∑ b, phase (τ b) * coeff b (F j)
    (∀ j, Sign (s j)) ∧
    (∀ a : J → ℝ, (∀ x, ∑ j, a j * F j x = 0) → ∑ j, a j * s j = 0) ∧
    (∀ j, ∃ b, coeff b (F j) ≠ 0) ∧
    ∀ (i j : J) (l : Cube I) (e : ZMod 2),
      (∀ x, F j x = phase e * (char l x * F i x)) →
      ∀ b, coeff b (F i) ≠ 0 → b ∈ spectrum F ∧ b+l ∈ spectrum F ∧
        s i * s j = phase (e + (τ b + τ (b+l))) := by
  simp only [← eval_apply]
  exact ⟨fun j => sign_preserved good (supported F j) (signs j),
    fun a h => balance F a h (evaluate τ),fun j => nonempty_support (signs j),
    fun i j => affine_reading good (supported F i) (supported F j) (signs i)⟩

assert_kernel_only TetraStereo.Combinatorics.ContactWalsh.char_mul
assert_kernel_only TetraStereo.Combinatorics.ContactWalsh.orthogonal
assert_kernel_only TetraStereo.Combinatorics.ContactWalsh.orthogonality
assert_kernel_only TetraStereo.Combinatorics.ContactWalsh.coeff_apply
assert_kernel_only TetraStereo.Combinatorics.ContactWalsh.coeff_char
assert_kernel_only TetraStereo.Combinatorics.ContactWalsh.inversion
assert_kernel_only TetraStereo.Combinatorics.ContactWalsh.eval_apply
assert_kernel_only TetraStereo.Combinatorics.ContactWalsh.eval_char
assert_kernel_only TetraStereo.Combinatorics.ContactWalsh.sumset_phase
assert_kernel_only TetraStereo.Combinatorics.ContactWalsh.product
assert_kernel_only TetraStereo.Combinatorics.ContactWalsh.sign_preserved
assert_kernel_only TetraStereo.Combinatorics.ContactWalsh.nonempty_support
assert_kernel_only TetraStereo.Combinatorics.ContactWalsh.shift
assert_kernel_only TetraStereo.Combinatorics.ContactWalsh.reading
assert_kernel_only TetraStereo.Combinatorics.ContactWalsh.affine_reading
assert_kernel_only TetraStereo.Combinatorics.ContactWalsh.balance
assert_kernel_only TetraStereo.Combinatorics.ContactWalsh.rephase

end
end TetraStereo.Combinatorics.ContactWalsh
