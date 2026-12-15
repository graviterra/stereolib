import TetraStereo.Combinatorics.UniversalEnergyScale
import TetraStereo.Combinatorics.UniversalEnergyLocal
import TetraStereo.Combinatorics.UniversalEnergyArc
import Mathlib.Data.Nat.Find

/-!
# From finite real decisions to exact paths

Every search below has its termination proof. The first finds a scale
at which close pairs cannot switch components. The second proves a
packing bound. Finally, a single existential query tests a bounded walk.
No path interpolation inside the original set is assumed.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open Set

variable {α : Type} [DecidableEq α] [Fintype α] (D : Formula α)
  (p : Potential α) (a : ℚ) (xs : List α) (full : ∀ i, i ∈ xs)
  (hc : IsCompact (below D p a)) (x y : α → ℚ)

include full hc in
theorem path_component {u v : α → ℝ} (hu : u ∈ below D p a) :
    JoinedIn (below D p a) u v ↔ v ∈ connectedComponentIn (below D p a) u := by
  constructor
  · rintro ⟨γ,hγ⟩
    exact (isPreconnected_range γ.continuous).subset_connectedComponentIn
      ⟨0,γ.source⟩ (range_subset_iff.mpr hγ) ⟨1,γ.target⟩
  intro hv
  have small := smallConnected_of_goodBall hc (Scale.all_good xs D p a full)
  obtain ⟨γ,hγ⟩ := small.path_near hc.isClosed (connectedComponentIn_subset _ _)
    isPreconnected_connectedComponentIn (mem_connectedComponentIn hu) hv one_pos
  exact ⟨γ,fun t => (hγ t).1⟩

def scaleAt (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)
theorem scaleAt_pos (n : ℕ) : 0 < scaleAt n := by unfold scaleAt; positivity

def scaleIndex := Nat.find (Scale.exists_cert xs D p a full hc)
def exactScale := scaleAt (scaleIndex D p a xs full hc)

theorem exactScale_pos : 0 < exactScale D p a xs full hc := scaleAt_pos _

theorem exactScale_reliable :
    Reliable (below D p a) (exactScale D p a xs full hc) :=
  (Scale.cert_iff _ _ _ _ full _ (exactScale_pos ..)).mp
    (Nat.find_spec (Scale.exists_cert xs D p a full hc))

variable (ε : ℚ) (he : 0 < ε)

include full hc he in
theorem pack_stops : ∃ n : ℕ, pack D p a xs ε (n+1) = false := by
  obtain ⟨n,hn⟩ := exists_not_packing hc (show 0 < (ε : ℝ) by exact_mod_cast he)
  refine ⟨n,?_⟩
  rw [← Bool.not_eq_true,pack_iff _ _ _ _ _ full he]
  exact hn

def capacity := Nat.find (pack_stops D p a xs full hc ε he)

theorem capacity_spec :
    ¬ Packing (below D p a) ε (capacity D p a xs full hc ε he + 1) := by
  rw [← pack_iff D p a xs ε full he]
  rw [Bool.not_eq_true]
  exact Nat.find_spec (pack_stops D p a xs full hc ε he)

/-- An exact decision for the open ε-neighborhood, even if the original
set has several components. -/
def tubeDecision := reach D p a xs ε x y (2 * capacity D p a xs full hc ε he)

theorem tubeDecision_iff (hx : realPoint x ∈ below D p a) (hy : realPoint y ∈ below D p a) :
    tubeDecision D p a xs full hc x y ε he = true ↔
      JoinedIn {z | ∃ w ∈ below D p a, dist z w < (ε : ℝ)} (realPoint x) (realPoint y) := by
  rw [tubeDecision,reach_iff _ _ _ _ _ _ _ full he]
  exact (path_near_iff_centres hx hy (by exact_mod_cast he)
    (capacity_spec D p a xs full hc ε he)).symm

def exactPath :=
  tubeDecision D p a xs full hc x y (exactScale D p a xs full hc)
    (exactScale_pos D p a xs full hc)

theorem exactPath_iff (hx : realPoint x ∈ below D p a) (hy : realPoint y ∈ below D p a) :
    exactPath D p a xs full hc x y = true ↔ JoinedIn (below D p a) (realPoint x) (realPoint y) := by
  rw [exactPath,tubeDecision_iff _ _ _ _ _ _ _ _ _ _ hx hy,path_component _ _ _ _ full hc hx]
  exact reliable_iff_component hc hx hy (by exact_mod_cast exactScale_pos D p a xs full hc)
    (exactScale_reliable D p a xs full hc)

theorem rejected_iff (hx : realPoint x ∈ below D p a) (hy : realPoint y ∈ below D p a) :
    exactPath D p a xs full hc x y = false ↔ ∃ f, verify D p a xs x y f = true := by
  rw [certificate_iff _ _ _ _ _ _ full hc hx hy,← path_component _ _ _ _ full hc hx,
    ← exactPath_iff _ _ _ _ full hc x y hx hy,Bool.not_eq_true]

assert_kernel_only path_component
assert_kernel_only exactScale_reliable
assert_kernel_only capacity_spec
assert_kernel_only tubeDecision_iff
assert_kernel_only exactPath_iff
assert_kernel_only rejected_iff
end TetraStereo.Combinatorics.Universal.Energy
