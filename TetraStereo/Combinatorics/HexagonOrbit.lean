import TetraStereo.Combinatorics.HexagonOrbitAccept
import TetraStereo.Combinatorics.HexagonOrbitMask

/-!
# The exact orbit count for the labelled seven-rung strip

Objects are real three-dimensional ideal placements of the 21 labelled
sites with straight bonds, excluding self-intersections. We quotient only
by proper rigid motions. The equivalence below gives a spatial meaning to
each entry in the previously checked integer table, with a representative
in one direction and seven determinant signs in the other.
-/

namespace TetraStereo.Combinatorics.HexagonOrbit

open TetraStereo.Combinatorics.HexagonEnumeration

noncomputable section

theorem Pose.fits_iff (p : Pose) : p.fits ↔ valid p.mask = true := by
  rw [←sample_fits]
  exact ⟨p.represented.fits, (Pose.mask_eq_iff.mp (Pose.sample_mask p.mask)).fits⟩

/-- No constraint for `none`, all five signs fixed for `some 0`, and the
indicated sign free for `some 1` through `some 5`. -/
def selected (r : Option ℕ) (p : Pose) : Prop :=
  p.fits ∧ match r with
  | none => True
  | some i => p.pinned i

def admitted : Option ℕ → List ℕ
  | none => accepted
  | some i => releasing i

theorem admitted_nodup (r : Option ℕ) : (admitted r).Nodup := by
  have ha : accepted.Nodup := List.nodup_range.filter valid
  cases r with
  | none => exact ha
  | some i => exact ha.filter (fun m => request m i)

theorem admitted_lt {r : Option ℕ} {n : ℕ} (h : n ∈ admitted r) : n < 128 := by
  have hn : n ∈ accepted := by
    cases r with
    | none => exact h
    | some i => exact (List.mem_filter.mp h).1
  exact List.mem_range.mp (List.mem_filter.mp hn).1

theorem selected_iff (r : Option ℕ) (p : Pose) :
    selected r p ↔ p.mask.val ∈ admitted r := by
  cases r <;> simp only [selected, Pose.fits_iff, Pose.pinned_iff, admitted, releasing,
    accepted, words, List.mem_filter, List.mem_range, p.mask.isLt, true_and, and_true]

abbrev Placement (r : Option ℕ) := {p : Pose // selected r p}

/-- The orbit relation explicitly requires a determinant-preserving
linear isometry and one translation acting on all sites. -/
def motion (r : Option ℕ) : Setoid (Placement r) where
  r p q := p.val.Congruent q.val
  iseqv := {
    refl := fun _ => Pose.mask_eq_iff.mp rfl
    symm := fun h => Pose.mask_eq_iff.mp (Pose.mask_eq_iff.mpr h).symm
    trans := fun h k => Pose.mask_eq_iff.mp ((Pose.mask_eq_iff.mpr h).trans
      (Pose.mask_eq_iff.mpr k))
  }

abbrev Orbit (r : Option ℕ) := Quotient (motion r)

def number (r : Option ℕ) : Orbit r → ↥(admitted r).toFinset :=
  Quotient.lift (fun p : Placement r =>
    ⟨p.val.mask.val, List.mem_toFinset.mpr ((selected_iff r p.val).mp p.property)⟩)
    (fun _ _ h => Subtype.ext (congrArg Fin.val (Pose.mask_eq_iff.mpr h)))

theorem number_injective (r : Option ℕ) : Function.Injective (number r) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro p q h
  apply Quotient.sound
  exact Pose.mask_eq_iff.mp (Fin.ext (congrArg Subtype.val h))

theorem number_surjective (r : Option ℕ) : Function.Surjective (number r) := by
  intro n
  have hn := List.mem_toFinset.mp n.property
  let m : Fin 128 := ⟨n.val, admitted_lt hn⟩
  have hs : selected r (sample m) := by
    rw [selected_iff, Pose.sample_mask]
    exact hn
  refine ⟨Quotient.mk (motion r) ⟨sample m, hs⟩, ?_⟩
  exact Subtype.ext (congrArg Fin.val (Pose.sample_mask m))

def spatial_equiv (r : Option ℕ) : Orbit r ≃ ↥(admitted r).toFinset :=
  Equiv.ofBijective (number r) ⟨number_injective r, number_surjective r⟩

theorem spatial_card (r : Option ℕ) : Nat.card (Orbit r) = (admitted r).length := by
  rw [Nat.card_congr (spatial_equiv r), Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup (admitted_nodup r)]

/-- Exactly 88 embedded labelled structures up to proper rigid motion. -/
theorem eighty_eight : Nat.card (Orbit none) = 88 :=
  (spatial_card none).trans total

/-- For the prescription false, true, true, true, false, releasing no hand
gives zero orbits. Releasing one gives exactly 2, 4, 4, 4, 2 in order. -/
theorem release_counts :
    Nat.card (Orbit (some 0)) = 0 ∧ Nat.card (Orbit (some 1)) = 2 ∧
    Nat.card (Orbit (some 2)) = 4 ∧ Nat.card (Orbit (some 3)) = 4 ∧
    Nat.card (Orbit (some 4)) = 4 ∧ Nat.card (Orbit (some 5)) = 2 := by
  simp only [spatial_card, admitted]
  exact counts

assert_kernel_only Pose.fits_iff
assert_kernel_only selected_iff
assert_kernel_only number_injective
assert_kernel_only number_surjective
assert_kernel_only spatial_card
assert_kernel_only eighty_eight
assert_kernel_only release_counts

end

end TetraStereo.Combinatorics.HexagonOrbit
