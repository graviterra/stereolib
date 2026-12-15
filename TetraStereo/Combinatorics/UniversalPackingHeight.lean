import TetraStereo.Combinatorics.UniversalPackingEvery
import TetraStereo.Combinatorics.UniversalPackingStressLocalTilt
import TetraStereo.Combinatorics.UniversalPackingChecked

/-!
# Every generic height order works exactly under the local half-space test

A failed independence test gives a dependence supported in a strict
half-space. Perturb the normal to separate all sites without changing
any of these strict signs. That height order still fails.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology
variable {I : Type}

namespace Net
variable {G : Net I} [DecidableRel G.edge] {p : I → V} [Fintype I]

theorem every_iff (ip : Function.Injective p) : G.EveryHeight p ↔ G.FreeStars p := by
  refine ⟨fun h => ?_,fun g => g.every⟩
  intro i f w s e
  obtain ⟨d,sep,keep⟩ := tilt_preserve ip f
  letI : LinearOrder I := LinearOrder.lift' (fun i => ⟪d,p i⟫_ℝ) sep
  let t : Finset I := Finset.univ
  let xs := t.sort (· ≥ ·)
  have full (j : I) : j ∈ xs := (t.mem_sort _).mpr (Finset.mem_univ j)
  have lt : xs.Pairwise (fun i j => ⟪d,p j⟫_ℝ < ⟪d,p i⟫_ℝ) := t.sortedGT_sort.pairwise
  exact (h d xs (t.sort_nodup _) full lt).eliminate lt (full i) w
    (fun j n => ⟨full j,(s j n).1,keep i j (s j n).2⟩) e

theorem checked_witness [DecidableEq I] (ip : Function.Injective p) (m : G.Lengths p)
    (stars : G.FreeStars p) {R : List (Reading I)} (h : G.Covers p R)
    {U : Set (I → V)} (o : IsOpen U) (u : p ∈ U)
    {xs : List I} (nd : xs.Nodup) (full : ∀ i, i ∈ xs)
    {d : V} (lt : xs.Pairwise (fun i j => ⟪d,p j⟫_ℝ < ⟪d,p i⟫_ℝ)) (ys : List I) :
    G.checked xs ys = some (G.rows xs) ∧
    ∃ z, G.Witness U xs z ∧ ∀ r ∈ R, r.same p (reconstruct (G.rows xs) z) := by
  have ok := stars.descend lt
  exact ⟨G.checked_of_independent ys nd full ok,G.contact_order ip m h nd full ok o u⟩

assert_kernel_only every_iff
assert_kernel_only checked_witness
end Net
end
end TetraStereo.Combinatorics.Universal.Packing
