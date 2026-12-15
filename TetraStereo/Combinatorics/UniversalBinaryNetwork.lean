import TetraStereo.Combinatorics.UniversalBinaryRadius
import TetraStereo.Combinatorics.UniversalBinarySpare
import TetraStereo.Combinatorics.UniversalBinaryHull
import TetraStereo.Combinatorics.UniversalPackingStressLocalHull
import TetraStereo.Combinatorics.UniversalPackingHeight

/-!
# Equivalence for all perturbations of a common ring system

For every simple graph, even at the threshold, the local criterion
exactly characterizes the simultaneous preservation of distinct sites
and all regular height orders, or equivalently of distinct sites and the
force-hull law. Obtuse reference stars reduce to ordinary hull distances.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonCage.Runtime UniversalStereo HexagonStrip
open Packing
open scoped InnerProductSpace
namespace Radius
noncomputable section
variable {I : Type} [Fintype I] {G : Net I} {p q : I → V} {i : I} {w : I → ℝ} {r : ℝ}

theorem spare_iff (ob : G.Obtuse p) : Safe G p r ↔ Spare G p r := by
  rw [closed_iff]
  refine ⟨fun keep => ?_,fun h _ mv => h.free ob mv⟩
  by_contra bad
  obtain ⟨e,move,fails⟩ := exists_bad_of_not_spare ob bad
  exact fails (keep _ (fun j => by simpa only [Pi.add_apply,add_sub_cancel_left] using move j))

def Preserves (P : (I → V) → Prop) (p : I → V) (r : ℝ) :=
  ∀ q : I → V, (∀ j, ‖q j-p j‖ ≤ r) → Function.Injective q ∧ P q

private theorem both (hr : 0 ≤ r) (P : (I → V) → Prop)
    (eq : ∀ q, Function.Injective q → (P q ↔ G.FreeStars q)) :
    Preserves P p r ↔ SiteClearance p r ∧ Safe G p r := by
  rw [closed_iff,clearance_iff hr]
  constructor
  · intro h
    constructor
    · intro e m
      exact (h (p+e) (by simpa only [Pi.add_apply,add_sub_cancel_left] using m)).1
    intro q mv
    obtain ⟨inj,ok⟩ := h q mv
    exact (eq q inj).mp ok
  rintro ⟨c,h⟩ q mv
  have inj : Function.Injective q := by
    have a := c (q-p) (fun i => mv i)
    rwa [add_sub_cancel] at a
  exact ⟨inj,(eq q inj).mpr (h q mv)⟩

theorem loads_iff (hr : 0 ≤ r) :
    Preserves G.AllForceHulls p r ↔ SiteClearance p r ∧ Safe G p r :=
  both hr _ fun _ inj => G.force_hull_iff inj

variable [DecidableRel G.edge]

theorem orders_iff (hr : 0 ≤ r) :
    Preserves G.EveryHeight p r ↔ SiteClearance p r ∧ Safe G p r :=
  both hr _ fun _ inj => Net.every_iff inj

theorem obtuse_orders_iff (hr : 0 ≤ r) (ob : G.Obtuse p) :
    Preserves G.EveryHeight p r ↔ SiteClearance p r ∧ Spare G p r := by
  rw [orders_iff hr,spare_iff ob]

theorem orders_iff_loads (hr : 0 ≤ r) :
    Preserves G.EveryHeight p r ↔ Preserves G.AllForceHulls p r := by
  rw [orders_iff hr,loads_iff hr]

assert_kernel_only spare_iff
assert_kernel_only loads_iff
assert_kernel_only orders_iff
assert_kernel_only obtuse_orders_iff
assert_kernel_only orders_iff_loads
end
end Radius
end TetraStereo.Combinatorics.Universal.Binary
