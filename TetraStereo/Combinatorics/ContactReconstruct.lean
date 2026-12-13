import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # Reconstructing a code from a majority and sampling a moment matrix

The recovery step needs only a strict majority of distinct codewords
in the restricted system. For the sampling estimate we work with
finite averages. The sample points need only be pairwise independent.
-/

namespace TetraStereo.Combinatorics.ContactReconstruct

open Finset
open scoped Classical
noncomputable section

section Recovery

variable {G V : Type*} [AddCommGroup G] [Module (ZMod 2) G]
  [AddCommGroup V] [Module ℝ V]

def readings (valid : V → Prop) (read : V → G) (W : Submodule ℝ V) :=
  {c | ∃ y ∈ W, valid y ∧ read y = c}

def covered (C : Submodule (ZMod 2) G) [Fintype C] (S : Set G) :=
  univ.filter (fun c : C => c.val ∈ S)

/-- Each codeword is already a difference of two available readings. -/
theorem two_readings (C : Submodule (ZMod 2) G) [Fintype C] (S : Set G)
    (majority : Fintype.card C < 2 * (covered C S).card) (u : C) :
    ∃ x ∈ S, ∃ y ∈ S, y - x = u.val := by
  let hit (x : C) := if x.val ∈ S then (1 : ℕ) else 0
  have shift : ∑ x : C, hit (x+u) = ∑ x : C, hit x :=
    Fintype.sum_equiv (Equiv.addRight u) _ hit fun _ => rfl
  by_contra bad
  have few (x : C) (_ : x ∈ univ) : hit x + hit (x+u) ≤ 1 := by
    by_cases hx : x.val ∈ S
    · have no : (x+u).val ∉ S := fun hy => bad ⟨_,hx,_,hy,by simp⟩
      simp only [hit,if_pos hx,if_neg no,add_zero,le_refl]
    · simp only [hit,if_neg hx,zero_add]
      split <;> omega
  have le := sum_le_sum few
  rw [sum_add_distrib,shift,← two_mul,sum_const,card_univ,smul_eq_mul,mul_one] at le
  simp only [hit,← card_filter] at le
  exact majority.not_ge le

/-- Specialize validity to sign assignments and the reading map to
their binary pair products. Linearity of the reading map is unnecessary. -/
theorem reconstruct (C : Submodule (ZMod 2) G) [Fintype C]
    (valid : V → Prop) (read : V → G) {U W : Submodule ℝ V}
    (exactly : readings valid read W = (C : Set G)) (sub : U ≤ W)
    (majority : Fintype.card C < 2 * (covered C (readings valid read U)).card) :
    Submodule.span (ZMod 2) (readings valid read U) = C := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro c ⟨y,hy,ok,rfl⟩
    rw [← exactly]
    exact ⟨y,sub hy,ok,rfl⟩
  · intro c hc
    obtain ⟨x,hx,y,hy,e⟩ := two_readings C _ majority ⟨c,hc⟩
    change y - x = c at e
    rw [← e]
    exact Submodule.sub_mem _ (Submodule.subset_span hy) (Submodule.subset_span hx)

end Recovery

section Moments

variable {X N Ω D : Type*}

def avg {A : Type*} [Fintype A] (f : A → ℝ) :=
  (Fintype.card A : ℝ)⁻¹ * ∑ a, f a

private theorem const_avg {A : Type*} [Fintype A] [Nonempty A] (r : ℝ) :
    avg (fun _ : A => r) = r := by
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero) _

private theorem avg_sum {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    avg (fun a => ∑ b, f a b) = ∑ b, avg (fun a => f a b) := by
  simp only [avg,← mul_sum]
  rw [sum_comm]

private theorem avg_left {A : Type*} [Fintype A] (r : ℝ) (f : A → ℝ) :
    avg (fun a => r * f a) = r * avg f := by
  simp only [avg,← mul_sum,mul_left_comm]

private theorem avg_right {A : Type*} [Fintype A] (f : A → ℝ) (r : ℝ) :
    avg (fun a => f a * r) = avg f * r := by
  simp only [avg,← sum_mul,mul_assoc]

private theorem avg_sub {A : Type*} [Fintype A] (f g : A → ℝ) :
    avg (fun a => f a - g a) = avg f - avg g := by
  simp [avg,sum_sub_distrib,mul_sub]

private theorem avg_comm {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  simp only [avg,← mul_sum]
  rw [sum_comm,mul_left_comm]

private theorem avg_exists {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    ∃ a, f a ≤ avg f := by
  by_contra! bad
  have lt := sum_lt_sum_of_nonempty univ_nonempty (fun a _ => bad a)
  have contra := mul_lt_mul_of_pos_left lt
    (show 0 < (Fintype.card A : ℝ)⁻¹ by have h : 0 < Fintype.card A := Fintype.card_pos; positivity)
  exact (lt_irrefl (avg f)) ((const_avg (A := A) (avg f)).symm.trans_lt contra)

variable [Fintype Ω] [Nonempty Ω] [Fintype X] [Nonempty X] [Fintype N] [Nonempty N]

/-- Uniform marginal and pairwise product identities under a uniform seed. -/
def PairwiseUniform (draw : Ω → N → X) : Prop :=
  (∀ i (f : X → ℝ), avg (fun u => f (draw u i)) = avg f) ∧
  ∀ i j, i ≠ j → ∀ f g : X → ℝ,
    avg (fun u => f (draw u i) * g (draw u j)) = avg f * avg g

omit [Nonempty Ω] in
private theorem variance {draw : Ω → N → X} (ok : PairwiseUniform draw) (f : X → ℝ) :
    avg (fun u => (avg (fun i => f (draw u i)) - avg f)^2) ≤
      (Fintype.card N : ℝ)⁻¹ * avg (fun x => f x ^ 2) := by
  let g := fun x => f x - avg f
  have zero : avg g = 0 := by simp [g,avg_sub,const_avg]
  have diag (i j : N) :
      avg (fun u => g (draw u i) * g (draw u j)) =
        if i = j then avg (fun x => g x ^ 2) else 0 := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      simp_rw [← sq]
      exact ok.1 i (fun x => g x ^ 2)
    · rw [if_neg h,ok.2 i j h,zero,zero_mul]
  have less : avg (fun x => g x ^ 2) ≤ avg (fun x => f x ^ 2) := by
    have eq : (fun x => g x ^ 2) =
        (fun x => f x ^ 2 - (2 * avg f * f x - (avg f)^2)) := by
      funext x
      unfold g
      ring
    rw [eq,avg_sub,avg_sub,avg_left,const_avg]
    nlinarith [sq_nonneg (avg f)]
  have expand (u : Ω) : (avg (fun i => f (draw u i)) - avg f)^2 =
      ((Fintype.card N : ℝ)⁻¹)^2 * ∑ i, ∑ j, g (draw u i) * g (draw u j) := by
    have eq : avg (fun i => f (draw u i)) - avg f = avg (fun i => g (draw u i)) := by
      simp only [g,avg_sub,const_avg]
    rw [eq,avg,mul_pow,sq (∑ i, g (draw u i)),sum_mul]
    simp only [mul_sum]
  simp_rw [expand]
  rw [avg_left,avg_sum]
  simp_rw [avg_sum,diag]
  simp only [sum_ite_eq,mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul]
  calc
    _ = (Fintype.card N : ℝ)⁻¹ * avg (fun x => g x ^ 2) := by
      have hn : (Fintype.card N : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left less (by positivity)

variable [Fintype D]

/-- One draw approximates the full vector mean with squared Euclidean
error at most 1/N for vectors in the unit ball. -/
theorem vector_mean {draw : Ω → N → X} (ok : PairwiseUniform draw) (Z : X → D → ℝ)
    (bound : ∀ x, ∑ d, Z x d ^ 2 ≤ 1) :
    ∃ u, (∑ d, (avg (fun i => Z (draw u i) d) - avg (fun x => Z x d))^2)
      ≤ (Fintype.card N : ℝ)⁻¹ := by
  obtain ⟨u,hu⟩ := avg_exists (fun u => ∑ d,
    (avg (fun i => Z (draw u i) d) - avg (fun x => Z x d))^2)
  refine ⟨u,hu.trans ?_⟩
  rw [avg_sum]
  apply (sum_le_sum (fun d _ => variance ok (fun x => Z x d))).trans
  rw [← mul_sum,← avg_sum]
  apply mul_le_of_le_one_right (by positivity)
  have le : avg (fun x => ∑ d, Z x d ^ 2) ≤ avg (fun _ : X => 1) :=
    mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ => bound x)) (by positivity)
  rwa [const_avg] at le

/-- Squared Frobenius error for the uncentered second-moment matrix. -/
def errorSq (Y : X → D → ℝ) (x : N → X) :=
  ∑ i, ∑ j, (avg (fun n => Y (x n) i * Y (x n) j) -
    avg (fun y => Y y i * Y y j))^2

theorem moment {draw : Ω → N → X} (ok : PairwiseUniform draw) (Y : X → D → ℝ)
    (bound : ∀ x, ∑ d, Y x d ^ 2 ≤ 1) :
    ∃ u, errorSq Y (draw u) ≤ (Fintype.card N : ℝ)⁻¹ := by
  let Z := fun (x : X) (p : D × D) => Y x p.1 * Y x p.2
  have small (x : X) : ∑ p, Z x p ^ 2 ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Z,mul_pow,← mul_sum,← sum_mul]
    have nn : 0 ≤ ∑ d, Y x d ^ 2 := sum_nonneg (fun d _ => sq_nonneg _)
    exact (mul_le_of_le_one_right nn (bound x)).trans (bound x)
  obtain ⟨u,hu⟩ := vector_mean ok Z small
  rw [Fintype.sum_prod_type] at hu
  exact ⟨u,hu⟩

end Moments

section Affine

variable {Ω X : Type*} [Fintype Ω] [Fintype X] [AddCommGroup X]

/-- Translating the first argument while keeping the second fixed
proves factorization of expectations. -/
private theorem decorrelate (p : Ω → X) (g : Ω → ℝ)
    (shift : ∀ c, ∃ e : Ω ≃ Ω, ∀ u, p (e u) = p u + c ∧ g (e u) = g u)
    (f : X → ℝ) : avg (fun u => f (p u) * g u) = avg f * avg g := by
  have same (c : X) :
      avg (fun u => f (p u + c) * g u) = avg (fun u => f (p u) * g u) := by
    obtain ⟨e,h⟩ := shift c
    unfold avg
    congr 1
    exact Fintype.sum_equiv e _ _ fun u => by rw [(h u).1,(h u).2]
  have across (u : Ω) : avg (fun c => f (p u + c) * g u) = avg f * g u := by
    rw [avg_right]
    have eq : avg (fun c => f (p u + c)) = avg f := by
      unfold avg
      congr 1
      exact Fintype.sum_equiv (Equiv.addLeft (p u)) _ _ (fun _ => rfl)
    rw [eq]
  have eq := avg_comm (fun (c : X) (u : Ω) => f (p u + c) * g u)
  simp only [same,const_avg,across,avg_left] at eq
  exact eq

variable {N : Type*} [AddCommGroup N] [Module (ZMod 2) N] [Module (ZMod 2) X]

abbrev Seed (N X : Type*) [AddCommGroup N] [AddCommGroup X]
    [Module (ZMod 2) N] [Module (ZMod 2) X] := (N →ₗ[ZMod 2] X) × X

def drawAffine (s : Seed N X) (i : N) := s.1 i + s.2

/-- Uniformly choosing a linear part and a translation gives pairwise
independent samples. Injectivity of the linear part is unnecessary. -/
theorem affine_uniform [Fintype (N →ₗ[ZMod 2] X)] :
    PairwiseUniform (drawAffine (N := N) (X := X)) := by
  have single (i : N) (f : X → ℝ) : avg (fun u : Seed N X => f (drawAffine u i)) = avg f := by
    have shift (c : X) : ∃ e : Seed N X ≃ Seed N X, ∀ u,
        drawAffine (e u) i = drawAffine u i + c ∧ (1 : ℝ) = 1 := by
      refine ⟨Equiv.addRight (0,c),fun u => ⟨?_,rfl⟩⟩
      simp [drawAffine,add_assoc]
    have eq := decorrelate (fun u => drawAffine u i) (fun _ => 1) shift f
    simpa only [mul_one,const_avg] using eq
  refine ⟨single,?_⟩
  · intro i j ne f g
    have shift (c : X) : ∃ e : Seed N X ≃ Seed N X, ∀ u,
        drawAffine (e u) i = drawAffine u i + c ∧
        g (drawAffine (e u) j) = g (drawAffine u j) := by
      have out : i - j ∉ (⊥ : Submodule (ZMod 2) N) := by simpa using sub_ne_zero.mpr ne
      obtain ⟨L,_,hL⟩ := LinearMap.exists_extend_of_notMem
        (K := ZMod 2) (0 : (⊥ : Submodule (ZMod 2) N) →ₗ[ZMod 2] X) out c
      rw [map_sub] at hL
      refine ⟨Equiv.addRight (L,-L j),fun u => ⟨?_,?_⟩⟩
      · change u.1 i + L i + (u.2 + -L j) = u.1 i + u.2 + c
        rw [← hL,sub_eq_add_neg]
        abel
      · congr 1
        change u.1 j + L j + (u.2 + -L j) = u.1 j + u.2
        abel
    rw [decorrelate (fun u => drawAffine u i) (fun u => g (drawAffine u j)) shift f]
    rw [single]

/-- Some affine restriction samples the moment matrix to the same
squared Frobenius tolerance as fully independent draws. -/
theorem affine_moment (N : Type*) [Fintype N] [AddCommGroup N] [Module (ZMod 2) N]
    {D : Type*} [Fintype D] (Y : X → D → ℝ) (bound : ∀ x, ∑ d, Y x d ^ 2 ≤ 1) :
    ∃ (A : N →ₗ[ZMod 2] X) (b : X),
      errorSq Y (fun n => A n + b) ≤ (Fintype.card N : ℝ)⁻¹ := by
  letI : Fintype (N →ₗ[ZMod 2] X) := Fintype.ofInjective
    (fun f : N →ₗ[ZMod 2] X => (f : N → X)) DFunLike.coe_injective
  obtain ⟨s,h⟩ := moment (affine_uniform (N := N) (X := X)) Y bound
  exact ⟨s.1,s.2,h⟩

end Affine

assert_kernel_only TetraStereo.Combinatorics.ContactReconstruct.two_readings
assert_kernel_only TetraStereo.Combinatorics.ContactReconstruct.reconstruct
assert_kernel_only TetraStereo.Combinatorics.ContactReconstruct.vector_mean
assert_kernel_only TetraStereo.Combinatorics.ContactReconstruct.moment
assert_kernel_only TetraStereo.Combinatorics.ContactReconstruct.affine_uniform
assert_kernel_only TetraStereo.Combinatorics.ContactReconstruct.affine_moment

end
end TetraStereo.Combinatorics.ContactReconstruct
