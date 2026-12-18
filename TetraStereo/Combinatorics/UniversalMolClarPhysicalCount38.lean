import TetraStereo.Combinatorics.UniversalMolClarPhysicalClasses38

/-! # A count of the successful choices with a full Z baseline

Use a strict total order on physical sites, first all the right
sites then all the left ones. Each unordered pair occurs once.
-/
namespace TetraStereo.Clar.Physical.Disk
open Finset Quantum Patch38
open scoped Classical ComplexConjugate
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
noncomputable section

def number : Site → ℕ := Sum.elim (fun k => 19+k.val) (fun k => k.val)

theorem numbered : Function.Injective number := by
  have h : ∀ i j, number i = number j → i = j := by decide +kernel
  exact fun _ _ => h _ _

theorem oriented {i j : Site} (h : i ≠ j) :
    (number i < number j ∧ ¬number j < number i) ∨
    (number j < number i ∧ ¬number i < number j) := by
  have n := numbered.ne h
  omega

def choices := univ.filter (fun p : Site × Site => number p.1 < number p.2)

def selected := choices.filter (fun p => part p.1 ≠ part p.2)

theorem member (i j : Site) :
    (i,j) ∈ selected ↔ number i < number j ∧ Works i j := by
  simp only [selected,choices,mem_filter,mem_univ,true_and]
  by_cases h : number i < number j
  · rw [works (fun e => by rw [e] at h;exact lt_irrefl _ h)]
  simp [h]

theorem count : choices.card = 703 ∧ selected.card = 526 := by decide +kernel

theorem count_supplements :
    (choices.filter fun p => Works p.1 p.2).card = 526 := by
  have e : (choices.filter fun p => Works p.1 p.2) = selected := by
    ext ⟨i,j⟩
    rw [member]
    simp [choices]
  exact e ▸ count.2

assert_kernel_only numbered
assert_kernel_only oriented
assert_kernel_only member
assert_kernel_only count
assert_kernel_only count_supplements
end
end TetraStereo.Clar.Physical.Disk
