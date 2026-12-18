import Mathlib.Data.Fintype.Perm
import TetraStereo.Combinatorics.UniversalMolClarSupportBalanced

/-! # Symmetric local component by finite averaging

The construction commutes with both spin constraints. On a locally
constant word it reproduces the original amplitude.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type*} {S K : Finset V} {p q : Equiv.Perm V}
  {f : Spin V → ℂ} {x : Spin V}

def Uniform (K : Finset V) (x : Spin V) := ∀ i ∈ K, ∀ j ∈ K, x i = x j

def FixedOutside (K : Finset V) (p : Equiv.Perm V) := ∀ j ∉ K, p j = j

theorem FixedOutside.mul (h : FixedOutside K p) (k : FixedOutside K q) :
    FixedOutside K (p * q) := by
  intro i m
  rw [Equiv.Perm.mul_apply,k i m,h i m]

theorem FixedOutside.inv (h : FixedOutside K p) : FixedOutside K p⁻¹ := by
  intro i m
  exact p.symm_apply_eq.mpr (h i m).symm

theorem FixedOutside.weaken (h : FixedOutside K p) (s : K ⊆ S) : FixedOutside S p :=
  fun j m => h j fun n => m (s n)

theorem FixedOutside.maps (h : FixedOutside K p) {i : V} (m : i ∈ K) : p i ∈ K := by
  by_contra n
  have e := p.injective (h _ n)
  exact n (e.symm ▸ m)

theorem FixedOutside.permute (h : FixedOutside K p) (a : V → ℂ) :
    ∑ j ∈ K, a (p j) = ∑ j ∈ K, a j := by
  refine sum_bij (fun j _ => p j) (fun _ m => h.maps m)
    (fun _ _ _ _ e => p.injective e) (fun j m => ⟨p.symm j,h.inv.maps m,p.apply_symm_apply j⟩)
    (fun _ _ => rfl)

theorem Uniform.fixed (u : Uniform K x) (h : FixedOutside K p) : x ∘ p = x := by
  funext i
  by_cases hi : i ∈ K
  · exact u _ (h.maps hi) _ hi
  · simp [h i hi]

variable [DecidableEq V]

def Symmetric (K : Finset V) (f : Spin V → ℂ) :=
  ∀ i ∈ K, ∀ j ∈ K, ∀ x : Spin V, f (x ∘ Equiv.swap i j) = f x

theorem flip_move (x : Spin V) (p : Equiv.Perm V) (i : V) :
    flipAt (p i) x ∘ p = flipAt i (x ∘ p) := by
  funext j
  simp [flipAt,p.injective.eq_iff]

theorem Symmetric.flat (s : Symmetric K f) (u : Uniform K x)
    {i j : V} (hi : i ∈ K) (hj : j ∈ K) : f (flipAt i x) = f (flipAt j x) := by
  have h : FixedOutside K (Equiv.swap i j) := fun k m =>
    Equiv.swap_apply_of_ne_of_ne (by rintro rfl;exact m hi) (by rintro rfl;exact m hj)
  have e := s i hi j hj (flipAt (Equiv.swap i j j) x)
  rwa [flip_move,u.fixed h,Equiv.swap_apply_right,eq_comm] at e

theorem Regular.permute (r : Regular S f) (h : FixedOutside S p) :
    Regular S (fun x => f (x ∘ p)) := by
  refine ⟨fun x y e => r.uses _ _ (fun _ m => e _ (h.maps m)),?_,?_⟩
  · intro x n
    have k := r.balanced (x ∘ p) n
    exact (h.permute (fun j => parity (x j))).symm.trans k
  · funext x
    rw [collective,← h.permute]
    simp only [flip_move]
    exact congrFun r.zero _

variable [Fintype V]

def block (K : Finset V) := univ.filter (FixedOutside K)
def project (K : Finset V) (f : Spin V → ℂ) (x : Spin V) :=
  ((block K).card : ℂ)⁻¹ * ∑ p ∈ block K, f (x ∘ p)

theorem mem_block : p ∈ block K ↔ FixedOutside K p := by
  simp [block]

theorem block_ne (K : Finset V) : (block K).card ≠ 0 := by
  exact card_ne_zero.mpr ⟨1,mem_block.mpr (fun _ _ => rfl)⟩

theorem Regular.project (r : Regular S f) (k : K ⊆ S) :
    Regular S (Support.project K f) := by
  have h (p : Equiv.Perm V) (m : p ∈ block K) := r.permute ((mem_block.mp m).weaken k)
  refine ⟨?_,?_,?_⟩
  · intro x y e
    exact congrArg (_ * ·) (sum_congr rfl fun p m => (h p m).uses _ _ e)
  · intro x n
    by_contra q
    exact n (by unfold Support.project;rw [sum_eq_zero fun p m => by
      by_contra z;exact q ((h p m).balanced x z),mul_zero])
  · funext x
    simp only [collective,Support.project,← mul_sum]
    rw [sum_comm,Pi.zero_apply]
    exact mul_eq_zero_of_right _ (sum_eq_zero fun p m => congrFun (h p m).zero x)

theorem Uniform.project (u : Uniform K x) (f : Spin V → ℂ) :
    Support.project K f x = f x := by
  have n : ((block K).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (block_ne K)
  unfold Support.project
  rw [sum_congr rfl (fun p m => congrArg f (u.fixed (mem_block.mp m))),sum_const,
    nsmul_eq_mul,inv_mul_cancel_left₀ n]

theorem project_symmetric (K : Finset V) (f : Spin V → ℂ) : Symmetric K (project K f) := by
  intro i hi j hj x
  let s : Equiv.Perm V := Equiv.swap i j
  have h : FixedOutside K s := fun k m =>
    Equiv.swap_apply_of_ne_of_ne (by rintro rfl;exact m hi) (by rintro rfl;exact m hj)
  unfold project
  congr 1
  apply sum_bij (fun p _ => s * p)
  · exact fun p m => mem_block.mpr (h.mul (mem_block.mp m))
  · exact fun _ _ _ _ e => mul_left_cancel e
  · exact fun p m => ⟨s⁻¹ * p,mem_block.mpr (h.inv.mul (mem_block.mp m)),mul_inv_cancel_left _ _⟩
  · exact fun _ _ => rfl

assert_kernel_only Regular.project
assert_kernel_only Uniform.project
assert_kernel_only project_symmetric
end
end TetraStereo.Clar.Support
