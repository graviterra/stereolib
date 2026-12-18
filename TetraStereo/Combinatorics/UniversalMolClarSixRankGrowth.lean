import TetraStereo.Combinatorics.UniversalMolClarSixRankRectangle

/-! # Every genuine ambiguity forces a large linearized image
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Frame Module

variable {P Q R S : ℂ[X]} {A T : Submodule ℂ ℂ[X]}

theorem block (f : Free P Q) (g : Free P R) (e : P*S = Q*R) :
    ∃ b : Bool → Bool → ℕ, b false false ≠ b true false ∧ b false false ≠ b false true ∧
      b false false + b true true = b true false + b false true ∧
      ∀ D : Submodule ℂ ℂ[X], P ∈ D → Q ∈ D → R ∈ D → S ∈ D →
        ∀ i j, b i j ∈ leads D := by
  obtain ⟨A,B,U,V,a,u,rfl,rfl,rfl,rfl⟩ := rectangle f g e
  obtain ⟨X,x,t,h⟩ := triangular a
  obtain ⟨Y,y,s,k⟩ := triangular u
  refine ⟨fun i j => (X i).natDegree + (Y j).natDegree,
    fun d => t (Nat.add_right_cancel d),fun d => s (Nat.add_left_cancel d),by ring,?_⟩
  intro D p q r z i j
  have v : X i ∈ D.comap (LinearMap.mulRight ℂ U) := h _ p r _
  have w : X i ∈ D.comap (LinearMap.mulRight ℂ V) := h _ q z _
  have l : Y j ∈ D.comap (LinearMap.mulLeft ℂ (X i)) := k _ v w _
  exact ⟨X i * Y j,l,mul_ne_zero (x _) (y _),natDegree_mul (x _) (y _)⟩

def Sparse (H : Type*) [Fintype H] (A : Submodule ℂ ℂ[X]) :=
  ∀ n ∈ leads A, ∃ v : Curve.Word H, code v = n

theorem growth {H : Type*} [Fintype H] [FiniteDimensional ℂ A] [FiniteDimensional ℂ T]
    (f : Free P Q) (g : Free P R) (e : P*S = Q*R)
    (s : Sparse H A) (p : P ∈ A) (q : Q ∈ A) (r : R ∈ A) (z : S ∈ A)
    (w : ∀ L ∈ A, L*P ∈ T ∧ L*Q ∈ T ∧ L*R ∈ T ∧ L*S ∈ T) :
    9 * finrank ℂ A ≤ 4 * finrank ℂ T := by
  obtain ⟨M,m,a⟩ := leading_degrees A
  obtain ⟨N,n,t⟩ := leading_degrees T
  obtain ⟨b,u,v,h,d⟩ := block f g e
  have y (i : M) : i.val ∈ leads A := by rw [←a];exact i.property
  choose x l using fun i : M => s _ (y i)
  have k : Function.Injective (fun i : M => code (x i)) := by
    intro i j c
    exact Subtype.ext ((l i).symm.trans (c.trans (l j)))
  rw [←m,←n,←Fintype.card_coe M]
  refine expansion x k b (fun i j => s _ (d A p q r z i j)) u v h N ?_
  intro i j k
  obtain ⟨L,c,o,b₁⟩ := y i
  obtain ⟨p',q',r',z'⟩ := w L c
  obtain ⟨K,D,y',b₂⟩ := d (T.comap (LinearMap.mulLeft ℂ L)) p' q' r' z' j k
  rw [l]
  change _ ∈ (N : Set ℕ)
  rw [t]
  exact ⟨L*K,D,mul_ne_zero o y',by rw [natDegree_mul o y',b₁,b₂]⟩

assert_kernel_only growth
end
end TetraStereo.Clar.Six.Rank
