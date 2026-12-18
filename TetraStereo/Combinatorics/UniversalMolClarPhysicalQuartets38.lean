import TetraStereo.Combinatorics.UniversalMolClarPhysicalCount38

/-! # The number of useful X/X/Z/Z site choices on the 38-spin patch

The X pair is ordered by site number. The Z pair is ordered by
profile, false before true. For an informative choice this counts
each unoriented spectator pair exactly once. Outcome signs are free.
-/
namespace TetraStereo.Clar.Physical.Disk
open Finset Quantum Patch38
open scoped Classical ComplexConjugate
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
noncomputable section

variable {i j a b : Site}

def side (i j : Site) (t : Bool) :=
  univ.filter fun a : Site => a ≠ i ∧ a ≠ j ∧ profile (part i) (part j) (part a) = t

def results (i j : Site) := side i j false ×ˢ side i j true

theorem membership :
    (a,b) ∈ results i j ↔ outside i j a ∧ outside i j b ∧
      profile (part i) (part j) (part a) = false ∧ profile (part i) (part j) (part b) = true := by
  simp [results,side,outside]
  tauto

theorem distinct (h : (a,b) ∈ results i j) : a ≠ b ∧ (b,a) ∉ results i j := by
  rw [membership] at h
  rw [membership,h.2.2.1,h.2.2.2]
  exact ⟨fun e => Bool.false_ne_true
    (h.2.2.1.symm.trans ((congrArg (fun x => profile (part i) (part j) (part x)) e).trans h.2.2.2)),
    by simp⟩

theorem ordered_iff (h : i ≠ j) (u : outside i j a) (v : outside i j b) (d : a ≠ b) (z : Bits Idx) :
    ((a,b) ∈ results i j ∨ (b,a) ∈ results i j) ↔
    Supplement G.edge (fun _ : Unit => marginal (quartet i j a b) (xmask i j) z) := by
  rw [membership,membership,event_iff h u v d z,splits]
  cases profile (part i) (part j) (part a) <;> cases profile (part i) (part j) (part b) <;>
    simp [u,v]

theorem quartets :
    (∑ p ∈ choices, (results p.1 p.2).card) = 155008 := by
  simp only [results,card_product]
  decide +kernel

assert_kernel_only distinct
assert_kernel_only ordered_iff
assert_kernel_only quartets
end
end TetraStereo.Clar.Physical.Disk
