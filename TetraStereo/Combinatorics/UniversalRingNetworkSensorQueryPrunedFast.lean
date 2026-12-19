import TetraStereo.Combinatorics.UniversalRingNetworkSensorQueryPruned
import TetraStereo.Combinatorics.UniversalRingNetworkSensorQueryPlacement

/-!
# Skip quantifier elimination on stable, geometrically mobile inputs

When every threshold has slack beyond the error budget, all the contact
bits are unchanged on a neighbourhood. If the graph has a terminal site,
one can break all geometric symmetries there with the lengths fixed.
Then only a finite check of the reference symmetries is needed.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorQuery
open Equiv Set HexagonStrip Universal UniversalStereo Universal.Choice.Orbit
open Recover SensorOrbit Filter Topology

variable {I : Type}

def slack (D : Table I) (bank : List ℚ) (r : ℚ) :=
  ∀ t ∈ bank, ∀ x, D x + (r : ℝ) < (t : ℝ) ∨ (t : ℝ) < D x - (r : ℝ)

variable (atoms : List I) (bond : I → I → Prop) (bank : List ℚ)
  (r : ℚ) (pool : List (Perm I)) {p : I → V}

theorem stable_reports [Fintype I] (hr : 0 ≤ r) (hc : slack (table p) bank r) :
    ∀ᶠ q in 𝓝 p, reports bond bank r p q := by
  have hr' : (0:ℝ) ≤ r := by exact_mod_cast hr
  have u : ∀ᶠ q in 𝓝 p, ∀ t ∈ bank, ∀ x, ∀ F, Within (table q) F (r : ℝ) →
      (F x < (t : ℝ) ↔ table p x < (t : ℝ)) := by
    apply (eventually_all_finite bank.finite_toSet).mpr
    intro t ht
    apply eventually_all.mpr
    intro x
    have ct : Continuous (fun q : I → V => table q x) := (continuous_apply x).comp continuous_table
    rcases hc t ht x with a|b
    · have w : ∀ᶠ q in 𝓝 p, table q x + (r : ℝ) < (t : ℝ) :=
        (isOpen_lt (ct.add continuous_const) continuous_const).mem_nhds a
      filter_upwards [w] with q w F h
      exact iff_of_true (by linarith only [(abs_le.mp (h x)).2,w]) (by linarith only [a,hr'])
    have w : ∀ᶠ q in 𝓝 p, (t : ℝ) < table q x - (r : ℝ) :=
      (isOpen_lt continuous_const (ct.sub continuous_const)).mem_nhds b
    filter_upwards [w] with q w F h
    exact iff_of_false (by linarith only [(abs_le.mp (h x)).1,w]) (by linarith only [b,hr'])
  filter_upwards [u] with q w F h g _ v t ht
  exact cut_iff.mpr fun x => (w t ht x F h).trans
    ((cut_iff.mp (v t ht) x).trans (w t ht _ F h).symm)

variable [DecidableEq I] [DecidableRel bond]

/-- A short-circuit test using a pool of graph symmetries. The correctness
theorem requires a realized reference, slack and a terminal site. -/
def quickCheck (D : I × I → ℚ) : Bool :=
  (live atoms bond pool D).any fun _ => true

theorem quick_iff (full : ∀ i, i ∈ atoms) (cover : ∀ g, candidate bond g → g ∈ pool)
    (D : I × I → ℚ) :
    quickCheck atoms bond pool D = true ↔
      ∃ g, candidate bond g ∧ Preserved (fun ij => (D ij : ℝ)) g := by
  simp [quickCheck,List.any_eq_true,mem_live atoms bond pool full cover]

theorem quick_eq [Fintype I] (full : ∀ i, i ∈ atoms)
    (cover : ∀ g, candidate bond g → g ∈ pool) (D : I × I → ℚ)
    (hr : 0 ≤ r) (hp : Function.Injective p) (hd : (fun ij => (D ij : ℝ)) = table p)
    (hc : slack (table p) bank r) {i j : I} (leaf : Leaf bond i j)
    (n : 4 ≤ Fintype.card I) :
    quickCheck atoms bond pool D = survivalCheck atoms bond .top bank r D := by
  have fea : table p ∈ feasible bond (table p) .top := ⟨⟨p,hp,rfl⟩,fun _ _ _ => rfl,trivial⟩
  have ev : table p ∈ closure (survivors bond (table p) .top bank r) := by
    apply (place_iff bond .top bank r p).mpr
    apply ((leaf.separate n hp).and_eventually (stable_reports bond bank r hr hc)).mono
    rintro q ⟨⟨h,a,_,k⟩,z⟩
    exact ⟨⟨⟨h,a,trivial⟩,z⟩,fun g e v => e.1 (k g v)⟩
  rw [Bool.eq_iff_iff,quick_iff atoms bond pool full cover,survivalCheck_iff atoms bond _ bank r full hr]
  dsimp only
  rw [hd,and_iff_left ev,and_iff_right fea]

assert_kernel_only stable_reports
assert_kernel_only quick_iff
assert_kernel_only quick_eq
end TetraStereo.Combinatorics.RingBoundary.Network.SensorQuery
