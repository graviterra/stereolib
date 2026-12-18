import TetraStereo.Combinatorics.UniversalMolClarPhysicalQuartets38
import TetraStereo.Combinatorics.UniversalMolClarPhysicalFanLocal50

/-! # Laboratory readout of the binary-column experiments

The entry points below use ordinary normalized laboratory signs.
The two graph counts assume that the computational table is available.
The single-setting menus are independent results. Conditional
tomography permits any two-site operator after each Z spectator
outcome. All recovery statements target the X/Z tables.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum
open scoped Classical
noncomputable section

theorem Disk.conditional {i j : Disk.Site} (h : i ≠ j) :
    Probe.Comprehensive Patch38.G.edge (fun _ : Unit => i) (fun _ => j) ↔
      Disk.part i ≠ Disk.part j := (Probe.single_pair h).trans (Disk.works h)

theorem Disk.full_conditional :
    (Disk.choices.filter fun q => Probe.Comprehensive Patch38.G.edge
      (fun _ : Unit => q.1) (fun _ => q.2)).card = 526 := by
  rw [←Disk.count_supplements]
  apply congrArg Finset.card
  apply filter_congr
  rintro ⟨i,j⟩ g
  have m : Disk.number i < Disk.number j := (mem_filter.mp g).2
  exact Probe.single_pair (show i ≠ j from fun e => m.ne (congrArg Disk.number e))

theorem pair_counts :
    Disk.choices.card = 703 ∧
    (Disk.choices.filter fun q => SufficientPair Patch38.G.edge q.1 q.2).card = 526 ∧
    Tile.choices.card = 1225 ∧
    (Tile.choices.filter fun q => SufficientPair Patch50.G.edge q.1 q.2).card = 56 :=
  ⟨Disk.count.1,Disk.count_supplements,Tile.possibilities,Tile.count⟩

assert_kernel_only event
assert_kernel_only joint
assert_kernel_only partial_read
assert_kernel_only range_iff
assert_kernel_only normalized38
assert_kernel_only signed38
assert_kernel_only conversion38
assert_kernel_only sign_change38
assert_kernel_only collision.atom
assert_kernel_only collision.best
assert_kernel_only collision.dichotomy
assert_kernel_only collision.quantized
assert_kernel_only collision.multipartite
assert_kernel_only cluster_equivalence
assert_kernel_only pair_iff
assert_kernel_only after_iff
assert_kernel_only reduced38
assert_kernel_only reduced_gap38
assert_kernel_only four_complete38
assert_kernel_only Disk.quartets
assert_kernel_only Probe.best
assert_kernel_only Probe.best_real
assert_kernel_only Probe.best_for_real
assert_kernel_only Probe.family_iff
assert_kernel_only Disk.full_conditional
assert_kernel_only Tile.full_conditional
assert_kernel_only Tile.menus
assert_kernel_only Tile.optimal
assert_kernel_only Tile.together
assert_kernel_only Tile.audit_minimum
assert_kernel_only Tile.joint_minimum
assert_kernel_only Probe.overlapping
assert_kernel_only Tile.Fan.sharp
assert_kernel_only Tile.Fan.six
assert_kernel_only Tile.Fan.minimum
assert_kernel_only Tile.Fan.conditional
assert_kernel_only pair_counts
end
end TetraStereo.Clar.Physical
