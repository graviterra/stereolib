import TetraStereo.Combinatorics.UniversalMolClarTorCostFill

/-! # The twelve core spins and the exterior partners

Q and R differ on six right and six left sites. Only one P bond
has both ends in this core. All other core spins have an exterior
P partner on a common dimer disjoint from the marker pair.
-/
namespace TetraStereo.Clar.TorCost.Locality
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Circle (pStar qStar rStar)
variable {h i n : ℕ}

variable {j : Fin h} {a : J}
def source : Finset J := {8,12,13,14,19,20}
def target : Finset J := {9,10,15,16,17,21}

def core (j : Fin h) : Finset (Loc h) :=
  source.image (right j) ∪ target.image (left j)

theorem source_in (j : Fin h) (m : a ∈ source) : right j a ∈ core j :=
  mem_union_left _ (mem_image_of_mem _ m)
theorem target_in (j : Fin h) (m : a ∈ target) : left j a ∈ core j :=
  mem_union_right _ (mem_image_of_mem _ m)

set_option maxHeartbeats 800000 in
theorem geometry :
    (∀ a, qStar a ≠ rStar a → a ∈ source ∧ qStar a ∈ target ∧ rStar a ∈ target) ∧
    (∀ a, qStar a = rStar a → a ∉ source ∧ qStar a ∉ target) ∧
    (∀ a ∈ source, a ≠ 13 → safe (Circle.invQ (pStar a)) ∧
      qStar (Circle.invQ (pStar a)) = pStar a) ∧
    (∀ a ∈ target, a ≠ 16 → safe (Circle.invP a) ∧ pStar (Circle.invP a) = a) := by
  unfold safe common
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem core_unchanged (e : common a) (x : Torus.State h) (c : Loc h) (m : c ∈ core j) :
    toggle j a x c = x c := by
  rcases mem_union.mp m with b|b
  · obtain ⟨k,t,rfl⟩ := mem_image.mp b
    exact toggle_away_right (by rintro rfl;exact (geometry.2.1 _ e).1 t)
  · obtain ⟨k,t,rfl⟩ := mem_image.mp b
    exact toggle_away_left (by rintro rfl;exact (geometry.2.1 _ e).2 t)

variable {A : Ens (Torus.State h) i} {B : Ens (Torus.State h) n}

theorem core_marker (A : Ens (Torus.State h) i) (B : Ens (Torus.State h) n) (j : Fin h) :
    Marker (core j) (obeys j pStar) (fill j (law A)) (fill j (law B)) := by
  refine ⟨right j 0,left j (pStar 0),toggle j 0,
    ⟨fill_mark _ _,fill_mark _ _,core_unchanged common0⟩,
    toggle_right _ _,fun _ => toggle_away_left (pq_separate 0),?_⟩
  intro x r
  have e := r 0
  rw [bondOK] at e
  rw [e]
  cases x (right j 0) <;> decide

theorem core_tests (wa : Balance A) (wb : Balance B)
    (a : Broad j (law A)) (b : Broad j (law B)) (t : TestsOn univ (law A) (law B)) :
    TestsOn (core j) (fill j (law A)) (fill j (law B)) := by
  have u : Relative (obeys j pStar) (fill j (law A)) (fill j (law B)) :=
    relative t (fun _ => fill_keep wa a) (fun _ => fill_keep wb b)
  have fixed (k : J) (g : safe k) : Holds (core j) (fill j (law A)) (fill j (law B)) (toggle j k) :=
    ⟨fill_safe wa a g,fill_safe wb b g,core_unchanged g.1⟩
  apply extract u (core_marker A B j) {right j 13,left j 16} card_le_two
  intro z m d
  rcases mem_union.mp m with l|l
  · obtain ⟨k,w,rfl⟩ := mem_image.mp l
    have r : k ≠ 13 := by rintro rfl; exact d (by simp)
    obtain ⟨g,p⟩ := geometry.2.2.1 k w r
    refine ⟨left j (pStar k),_,fixed _ g,fun x => ?_,fun x e => ?_⟩
    · have z := toggle_left j (Circle.invQ (pStar k)) x
      rwa [p] at z
    · have y := e k
      rw [bondOK] at y
      rw [y,Bool.not_not]
  · obtain ⟨k,w,rfl⟩ := mem_image.mp l
    have r : k ≠ 16 := by rintro rfl; exact d (by simp)
    obtain ⟨g,p⟩ := geometry.2.2.2 k w r
    refine ⟨right j (Circle.invP k),_,fixed _ g,toggle_right _ _,fun x e => ?_⟩
    have y := e (Circle.invP k)
    rwa [bondOK,p] at y

assert_kernel_only geometry
assert_kernel_only core_tests
end
end TetraStereo.Clar.TorCost.Locality
