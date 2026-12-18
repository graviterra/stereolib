import TetraStereo.Combinatorics.UniversalMolClarSupportIsolation
import TetraStereo.Combinatorics.UniversalMolClarSupportAxes

/-! # The two spin constraints on residual arrays

The quantitative proof keeps exact spin balance and the collective
equation under every deletion. It allows nonzero amplitudes on forbidden
words. Both spectator conditions are preserved by the forced readouts.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type*} {S : Finset V} {i a b : V}
  {E : V → V → Prop} {f g : Spin V → ℂ} {x : Spin V}

def charge (S : Finset V) (x : Spin V) := ∑ j ∈ S, parity (x j)
def Balanced (S : Finset V) (f : Spin V → ℂ) := ∀ x, f x ≠ 0 → charge S x = 0

theorem Uses.sub (p : Uses S f) (q : Uses S g) : Uses S (f-g) :=
  fun x y e => by rw [Pi.sub_apply,Pi.sub_apply,p x y e,q x y e]

theorem Balanced.sub (p : Balanced S f) (q : Balanced S g) : Balanced S (f-g) := by
  intro x m
  by_cases n : f x = 0
  · exact q x (by simpa [n] using m)
  exact p x n

variable [DecidableEq V]

structure Regular (S : Finset V) (f : Spin V → ℂ) : Prop where
  uses : Uses S f
  balanced : Balanced S f
  zero : collective S f = 0

theorem member_uses (h : f ∈ span E S) : Uses S f := by
  unfold span at h
  induction h using Submodule.span_induction with
  | mem _ a => exact Product.uses a
  | zero => exact fun _ _ _ => rfl
  | add _ _ _ _ p q =>
    exact fun x y e => by rw [Pi.add_apply,Pi.add_apply,p x y e,q x y e]
  | smul _ _ _ p => exact fun x y e => by rw [Pi.smul_apply,Pi.smul_apply,p x y e]

theorem Regular.sub (p : Regular S f) (q : Regular S g) : Regular S (f-g) := by
  refine ⟨p.uses.sub q.uses,p.balanced.sub q.balanced,?_⟩
  rw [show collective S (f-g) = collective S f - collective S g by
    funext x;simp [collective,sum_sub_distrib],p.zero,q.zero,sub_zero]

theorem charge_pair (hi : i ∈ S) (ha : a ∈ S) (d : i ≠ a) (x : Spin V) (u : Bool) :
    charge S (assign i a x u) = charge (cut S i a) x := by
  rw [charge,split_sum hi ha d,assign_first,assign_second d,← add_assoc,
    parity_cancel _ _ (by cases u <;> decide),zero_add]
  exact sum_congr rfl fun _ m => by rw [assign_away (mem_cut.mp m).2.1 (mem_cut.mp m).1]

theorem Balanced.part (h : Balanced S f) (hi : i ∈ S) (ha : a ∈ S) (d : i ≠ a)
    (u : Spin V → Bool) : Balanced (cut S i a) (part i a u f) := by
  intro x n
  rw [← charge_pair hi ha d x (u x)]
  exact h _ (right_ne_zero_of_mul n)

theorem Regular.one (h : Regular S f) (hi : i ∈ S) (ha : a ∈ S) (d : i ≠ a)
    (z : ∀ x, x i = x a → f x = 0) :
    Regular (cut S i a) (part i a (fun _ => false) f) := by
  have u : Uses (cut S i a) (part i a (fun _ => false) f) :=
    h.uses.part (fun _ _ _ => rfl)
  have c := h.zero
  rw [split_one hi ha d h.zero z,collective_attach hi ha d u] at c
  exact ⟨u,h.balanced.part hi ha d _,detach_zero d u.collective c⟩

theorem Regular.two (h : Regular S f) (hi : i ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (d : i ≠ a) (e : i ≠ b) (ab : a ≠ b)
    (z : ∀ x, x i = x a → x i = x b → f x = 0) :
    Regular (cut S i a) (part i a (fun x => x b) f) := by
  have u : Uses (cut S i a) (part i a (fun x => x b) f) :=
    h.uses.part (fun _ _ t => t _ (mem_cut.mpr ⟨ab.symm,e.symm,hb⟩))
  have v : Uses (cut S i b) (part i b (fun x => x a) f) :=
    h.uses.part (fun _ _ t => t _ (mem_cut.mpr ⟨ab,d.symm,ha⟩))
  have add (p q : Spin V → ℂ) : collective S (p+q) = collective S p + collective S q := by
    funext x
    simp only [collective,Pi.add_apply,sum_add_distrib]
  have c := h.zero
  rw [split_two hi ha hb d e ab h.zero z,add,
    collective_attach hi ha d u,collective_attach hi hb e v] at c
  exact ⟨u,h.balanced.part hi ha d _,detach_sum d e ab u.collective c⟩

assert_kernel_only Regular.one
assert_kernel_only Regular.two
end
end TetraStereo.Clar.Support
