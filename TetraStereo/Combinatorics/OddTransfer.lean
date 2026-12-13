import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Choose
import TetraStereo.KernelOnly

/-! # Transfer of integer-valued mirror detectors at odd index

At a fixed degree bound, take any submodule of integer-valued functions
closed under transport. For a subgroup of odd index we sum one translate
per left coset. No division is needed. Each value of the resulting
function is again odd, so cancellation cannot create a zero.

The subgroup need not be normal. Neither the group nor the configuration
space needs to be finite. Only the coset space is summed over.
-/

namespace TetraStereo.Combinatorics.OddTransfer

variable {G X : Type*} [Group G] [MulAction G X]

/-- A hand detector at the bound specified by D. Integer parity and
antisymmetry under the mirror are distinct conditions. -/
structure Detector (H : Subgroup G) (D : Submodule ℤ (X → ℤ)) (mirror : X → X)
    (f : X → ℤ) : Prop where
  bounded : f ∈ D
  invariant : ∀ g ∈ H, ∀ x, f (g • x) = f x
  antisymmetric : ∀ x, f (mirror x) = -f x
  odd : ∀ x, Odd (f x)

variable {H : Subgroup G} {D : Submodule ℤ (X → ℤ)} {mirror : X → X} {f : X → ℤ}

/-- A detector excludes even a single mirror correspondence in its group. -/
theorem Detector.no_mirror (hf : Detector H D mirror f) (g : G) (hg : g ∈ H) (x : X) :
    g • x ≠ mirror x := by
  intro e
  have h := hf.invariant g hg x
  rw [e, hf.antisymmetric] at h
  obtain ⟨k, hk⟩ := hf.odd x
  omega

private theorem odd_sum {I : Type*} [Fintype I] (n : Odd (Fintype.card I))
    (v : I → ℤ) (hv : ∀ i, Odd (v i)) : Odd (∑ i, v i) := by
  choose k hk using (show ∀ i, ∃ t, v i = 2 * t + 1 from hv)
  have h : (∑ i, v i) = 2 * (∑ i, k i) + (Fintype.card I : ℤ) := by
    simp [hk, Finset.sum_add_distrib, Finset.mul_sum]
  rw [h]
  exact (even_two_mul _).add_odd n.natCast

section Cosets

variable (H) [Fintype (G ⧸ H)]

/-- Sum over left cosets using the inverse action on the argument. -/
noncomputable def transfer (f : X → ℤ) : X → ℤ :=
  ∑ q : G ⧸ H, fun x => f (q.out⁻¹ • x)

theorem transfer_apply (f : X → ℤ) (x : X) :
    transfer H f x = ∑ q : G ⧸ H, f (q.out⁻¹ • x) := by
  rw [transfer, Finset.sum_apply]

/-- Each translated summand satisfies the same degree bound. -/
theorem transfer_mem
    (stable : ∀ (g : G) (u : X → ℤ), u ∈ D → (fun x => u (g⁻¹ • x)) ∈ D)
    (hf : f ∈ D) : transfer H f ∈ D :=
  D.sum_mem fun q _ => stable q.out f hf

/-- Translating the cosets permutes the summands. The difference
between chosen representatives lies in the subgroup. -/
theorem transfer_invariant (hf : ∀ h ∈ H, ∀ x, f (h • x) = f x)
    (g : G) (x : X) : transfer H f (g • x) = transfer H f x := by
  rw [transfer_apply, transfer_apply]
  symm
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ ?_
  intro q
  change f (q.out⁻¹ • x) = f ((g • q).out⁻¹ • g • x)
  have mem : (g • q).out⁻¹ * (g * q.out) ∈ H := by
    apply QuotientGroup.eq.mp
    exact (QuotientGroup.out_eq' (g • q)).trans (MulAction.Quotient.mk_smul_out H g q).symm
  simpa only [mul_smul, smul_inv_smul] using (hf _ mem (q.out⁻¹ • x)).symm

theorem transfer_mirror (comm : ∀ (g : G) x, mirror (g • x) = g • mirror x)
    (hf : ∀ x, f (mirror x) = -f x) (x : X) :
    transfer H f (mirror x) = -transfer H f x := by
  rw [transfer_apply, transfer_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun q _ => by rw [← comm, hf]

theorem transfer_odd (index : Odd H.index) (hf : ∀ x, Odd (f x)) (x : X) :
    Odd (transfer H f x) := by
  rw [transfer_apply]
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card] at index
  exact odd_sum index _ fun _ => hf _

end Cosets

/-- Existence at any transport-stable degree bound is equivalent for
the whole group and a subgroup of odd index. The index hypothesis itself
supplies finiteness of the quotient in the transfer direction. -/
theorem exists_iff (index : Odd H.index)
    (comm : ∀ (g : G) x, mirror (g • x) = g • mirror x)
    (stable : ∀ (g : G) (u : X → ℤ), u ∈ D → (fun x => u (g⁻¹ • x)) ∈ D) :
    (∃ f, Detector (⊤ : Subgroup G) D mirror f) ↔ ∃ f, Detector H D mirror f := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, hf.bounded, fun g _ => hf.invariant g (Subgroup.mem_top _),
      hf.antisymmetric, hf.odd⟩
  · rintro ⟨f, hf⟩
    have nz : H.index ≠ 0 := by obtain ⟨k, hk⟩ := index; omega
    letI := Subgroup.fintypeOfIndexNeZero nz
    exact ⟨transfer H f, transfer_mem H stable hf.bounded,
      fun g _ => transfer_invariant H hf.invariant g,
      transfer_mirror H comm hf.antisymmetric, transfer_odd H index hf.odd⟩

assert_kernel_only TetraStereo.Combinatorics.OddTransfer.Detector.no_mirror
assert_kernel_only TetraStereo.Combinatorics.OddTransfer.transfer_apply
assert_kernel_only TetraStereo.Combinatorics.OddTransfer.transfer_mem
assert_kernel_only TetraStereo.Combinatorics.OddTransfer.transfer_invariant
assert_kernel_only TetraStereo.Combinatorics.OddTransfer.transfer_mirror
assert_kernel_only TetraStereo.Combinatorics.OddTransfer.transfer_odd
assert_kernel_only TetraStereo.Combinatorics.OddTransfer.exists_iff

end TetraStereo.Combinatorics.OddTransfer
