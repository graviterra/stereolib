import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # Rigidity of ternary lifts with binary-linear supports

Assume that the supports of all ternary vectors of a real subspace
are closed under symmetric difference. Choose finitely many pivot
coordinates that detect zero and realize all singleton supports after
restriction. Every ternary vector is then reconstructed from those
pivot values using any choice of singleton representatives.
-/

namespace TetraStereo.Combinatorics.ContactRigidity

open Finset
variable {I : Type*} {V : Submodule ℝ (I → ℝ)} {B : Finset I}
  {a : I → I → ℝ} {d : I → ℝ}

def Digit (x : ℝ) : Prop := x = 0 ∨ x = 1 ∨ x = -1
def Ternary (x : I → ℝ) : Prop := ∀ j, Digit (x j)

/-- The zeros of a lift of the XOR mask are precisely the positions
where the two input masks agree. -/
def Closed (V : Submodule ℝ (I → ℝ)) : Prop :=
  ∀ x ∈ V, Ternary x → ∀ y ∈ V, Ternary y →
    ∃ b ∈ V, Ternary b ∧ ∀ j, b j = 0 ↔ (x j = 0 ↔ y j = 0)

def Detects (V : Submodule ℝ (I → ℝ)) (B : Finset I) : Prop :=
  ∀ x ∈ V, Ternary x → (∀ j ∈ B, x j = 0) → x = 0

def Pivots (V : Submodule ℝ (I → ℝ)) (B : Finset I) (a : I → I → ℝ) : Prop :=
  ∀ i ∈ B, a i ∈ V ∧ Ternary (a i) ∧ a i i ≠ 0 ∧
    ∀ j ∈ B, j ≠ i → a i j = 0

private theorem half_digit {x y b : ℝ} (hx : Digit x) (hy : Digit y)
    (hb : Digit b) (mask : b = 0 ↔ (x = 0 ↔ y = 0)) :
    Digit ((2 : ℝ)⁻¹ * (y + b - x)) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;> norm_num at mask <;> norm_num [Digit]

private theorem align {x y : ℝ} (hx : Digit x) (hy : Digit y) (nx : x ≠ 0) (ny : y ≠ 0) :
    x = y ∨ x = -y := by
  rcases hx.resolve_left nx with rfl | rfl <;>
    rcases hy.resolve_left ny with rfl | rfl <;> simp

private theorem neg_ternary (t : Ternary d) : Ternary (-d) := by
  intro j
  rw [Pi.neg_apply]
  rcases t j with h | h | h <;> simp [Digit,h]

/-- Eliminate one active pivot by taking an XOR lift b and forming the
ternary vector (y+b-d)/2. Both new vectors vanish on that pivot. -/
theorem in_span (closed : Closed V) (detect : Detects V B) (piv : Pivots V B a)
    (hd : d ∈ V) (td : Ternary d) :
    d ∈ Submodule.span ℝ (a '' (B : Set I)) := by
  classical
  let S := Submodule.span ℝ (a '' (B : Set I))
  suffices aux : ∀ T : Finset I, T ⊆ B → ∀ x ∈ V, Ternary x →
      (∀ j ∈ B, j ∉ T → x j = 0) → x ∈ S from
    aux B (Subset.rfl) d hd td (fun _ h ne => (ne h).elim)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ x hx tx off
    rw [detect x hx tx (fun j hj => off j hj (by simp))]
    exact S.zero_mem
  | @insert i T _ ih =>
    intro sub x hx tx off
    have hi := sub (mem_insert_self i T)
    have smaller : T ⊆ B := fun j hj => sub (mem_insert_of_mem hj)
    have vanish (j) (hj : j ∈ B) (out : j ∉ T) (ne : j ≠ i) : x j = 0 :=
      off j hj (by simp [ne,out])
    by_cases nx : x i = 0
    · apply ih smaller x hx tx
      intro j hj out
      by_cases eq : j = i
      · exact eq.symm ▸ nx
      · exact vanish j hj out eq
    obtain ⟨ha,ta,na,other⟩ := piv i hi
    have sa : a i ∈ S := Submodule.subset_span ⟨i,hi,rfl⟩
    have pick : ∃ y ∈ V, Ternary y ∧ y ∈ S ∧ y i = x i ∧
        ∀ j ∈ B, j ≠ i → y j = 0 := by
      rcases align (tx i) (ta i) nx na with eq | eq
      · exact ⟨a i,ha,ta,sa,eq.symm,other⟩
      · exact ⟨-a i,V.neg_mem ha,neg_ternary ta,S.neg_mem sa,eq.symm,
          fun j hj ne => by rw [Pi.neg_apply,other j hj ne,neg_zero]⟩
    obtain ⟨y,hy,ty,sy,yi,yo⟩ := pick
    obtain ⟨b,hb,tb,mask⟩ := closed x hx tx y hy ty
    let z := (2 : ℝ)⁻¹ • (y + b - x)
    have hz : z ∈ V := V.smul_mem _ (V.sub_mem (V.add_mem hy hb) hx)
    have tz : Ternary z := fun j => half_digit (tx j) (ty j) (tb j) (mask j)
    have agree (j) (hj : j ∈ B) (out : j ∉ T) : y j = x j := by
      by_cases eq : j = i
      · exact eq.symm ▸ yi
      · rw [yo j hj eq,vanish j hj out eq]
    have bo (j) (hj : j ∈ B) (out : j ∉ T) : b j = 0 :=
      (mask j).mpr (by rw [agree j hj out])
    have sb := ih smaller b hb tb bo
    have sz := ih smaller z hz tz (fun j hj out =>
      by simp [z,bo j hj out,agree j hj out])
    have reconstruct : x = y + b - (2 : ℝ) • z := by
      funext j
      simp only [z,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [reconstruct]
    exact S.sub_mem (S.add_mem sy sb) (S.smul_mem _ sz)

/-- Each pivot value is multiplied by the pivot sign of its chosen
representative. This normalizes either orientation to a unit pivot. -/
theorem reconstruct (closed : Closed V) (detect : Detects V B) (piv : Pivots V B a)
    (hd : d ∈ V) (td : Ternary d) (j : I) :
    d j = ∑ i ∈ B, (d i * a i i) * a i j := by
  classical
  have h := in_span closed detect piv hd td
  clear hd td
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,hi,rfl⟩ := hy
    obtain ⟨_,ta,nz,other⟩ := piv i hi
    rw [sum_eq_single_of_mem i hi (fun k hk ne => by rw [other k hk ne]; ring)]
    rcases (ta i).resolve_left nz with eq | eq <;> rw [eq] <;> ring
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
    exact congrArg₂ (· + ·) hx hy
  | smul c x _ hx =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
    simpa only [mul_assoc] using congrArg (c * ·) hx

/-- Two lifts agreeing in signed value on all pivots are equal. -/
theorem unique (closed : Closed V) (detect : Detects V B) (piv : Pivots V B a)
    {x y : I → ℝ} (hx : x ∈ V) (tx : Ternary x) (hy : y ∈ V) (ty : Ternary y)
    (agree : ∀ i ∈ B, x i = y i) : x = y := by
  funext j
  rw [reconstruct closed detect piv hx tx j,reconstruct closed detect piv hy ty j]
  exact sum_congr rfl (fun i hi => by rw [agree i hi])

assert_kernel_only TetraStereo.Combinatorics.ContactRigidity.in_span
assert_kernel_only TetraStereo.Combinatorics.ContactRigidity.reconstruct
assert_kernel_only TetraStereo.Combinatorics.ContactRigidity.unique

end TetraStereo.Combinatorics.ContactRigidity
