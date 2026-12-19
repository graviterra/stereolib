import TetraStereo.KernelOnly
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card

/-!
# Executable closure of observed differences

The search starts at the identity and multiplies newly discovered elements
on the right by the generators and their inverses. A layer with no new
elements certifies completion. A bound on the size of the generated
subgroup suffices for fuel, even if the ambient group is infinite.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Flex
open Finset

variable {M : Type*} [Group M] [DecidableEq M]

private def letters (S : Finset M) := S ∪ S.image Inv.inv

private def nextLayer (A seen fresh : Finset M) : Finset M :=
  ((fresh ×ˢ A).image (fun p => p.1 * p.2)) \ seen

private def walk (A : Finset M) : ℕ → Finset M → Finset M → Finset M
  | 0, seen, _ => seen
  | fuel + 1, seen, fresh =>
    let new := nextLayer A seen fresh
    if new = ∅ then seen else walk A fuel (seen ∪ new) new

/-- No enumeration of the ambient group is required at runtime. -/
def generate (fuel : ℕ) (S : Finset M) : Finset M :=
  walk (letters S) fuel {1} {1}

private theorem step_sound {S seen fresh : Finset M}
    (sound : ∀ x ∈ seen, x ∈ Subgroup.closure (S : Set M)) (sub : fresh ⊆ seen) :
    ∀ x ∈ seen ∪ nextLayer (letters S) seen fresh, x ∈ Subgroup.closure (S : Set M) := by
  intro x hx
  rcases mem_union.mp hx with old | added
  · exact sound x old
  obtain ⟨⟨y,a⟩,p,rfl⟩ := mem_image.mp (mem_sdiff.mp added).1
  obtain ⟨hy,ha⟩ := mem_product.mp p
  refine (Subgroup.closure (S : Set M)).mul_mem (sound y (sub hy)) ?_
  change a ∈ letters S at ha
  rcases mem_union.mp ha with h | h
  · exact Subgroup.subset_closure h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact (Subgroup.closure (S : Set M)).inv_mem (Subgroup.subset_closure hz)

private theorem walk_sound (S : Finset M) (fuel : ℕ) (seen fresh : Finset M)
    (sound : ∀ x ∈ seen, x ∈ Subgroup.closure (S : Set M)) (sub : fresh ⊆ seen) :
    ∀ x ∈ walk (letters S) fuel seen fresh, x ∈ Subgroup.closure (S : Set M) := by
  induction fuel generalizing seen fresh with
  | zero => exact sound
  | succ n ih =>
    simp only [walk]
    split
    · exact sound
    exact ih _ _ (step_sound sound sub) subset_union_right

/-- Insufficient fuel cannot introduce a false positive. -/
theorem generate_sound (fuel : ℕ) (S : Finset M) :
    ∀ x ∈ generate fuel S, x ∈ Subgroup.closure (S : Set M) :=
  walk_sound S fuel {1} {1} (by simp) (Subset.rfl)

private theorem walk_complete (S U : Finset M)
    (cover : ∀ x ∈ Subgroup.closure (S : Set M), x ∈ U)
    (fuel : ℕ) (seen fresh : Finset M)
    (sound : ∀ x ∈ seen, x ∈ Subgroup.closure (S : Set M)) (sub : fresh ⊆ seen)
    (one : 1 ∈ seen)
    (closed : ∀ x ∈ seen, x ∉ fresh → ∀ a ∈ letters S, x * a ∈ seen)
    (budget : U.card ≤ seen.card + fuel) :
    ∀ x ∈ Subgroup.closure (S : Set M), x ∈ walk (letters S) fuel seen fresh := by
  induction fuel generalizing seen fresh with
  | zero =>
    have inc : seen ⊆ U := fun x hx => cover x (sound x hx)
    have eq := eq_of_subset_of_card_le inc (by simpa using budget)
    rw [walk,eq]
    exact cover
  | succ n ih =>
    let D := nextLayer (letters S) seen fresh
    have step (x : M) (hx : x ∈ seen) (a : M) (ha : a ∈ letters S) :
        x * a ∈ seen ∪ D := by
      by_cases done : x * a ∈ seen
      · exact mem_union.mpr (.inl done)
      by_cases h : x ∈ fresh
      · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨mem_image.mpr
          ⟨(x,a),mem_product.mpr ⟨h,ha⟩,rfl⟩,done⟩))
      exact (done (closed x hx h a ha)).elim
    rw [walk]
    by_cases stop : D = ∅
    · rw [if_pos stop]
      rw [stop,union_empty] at step
      intro x hx
      exact Subgroup.closure_induction_right (p := fun y _ => y ∈ seen) one
        (fun y _ a ha hy => step y hy a (mem_union.mpr (.inl ha)))
        (fun y _ a ha hy => step y hy a⁻¹
          (mem_union.mpr (.inr (mem_image.mpr ⟨a,ha,rfl⟩)))) hx
    rw [if_neg stop]
    have larger : seen.card < (seen ∪ D).card := by
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr stop
      exact card_lt_card ⟨subset_union_left,fun back =>
        (mem_sdiff.mp hx).2 (back (mem_union.mpr (.inr hx)))⟩
    refine ih (seen ∪ D) D (step_sound sound sub) subset_union_right
      (mem_union.mpr (.inl one)) ?_ (by omega)
    intro x hx old
    exact step x ((mem_union.mp hx).resolve_right old)

/-- A finite cover of the generated subgroup suffices regardless of
the ambient cardinality. The cover is used only in the proof. -/
theorem generate_in (S : Finset M) {fuel : ℕ} {U : Finset M}
    (cover : ∀ x ∈ Subgroup.closure (S : Set M), x ∈ U) (enough : U.card ≤ fuel) (x : M) :
    x ∈ generate fuel S ↔ x ∈ Subgroup.closure (S : Set M) := by
  refine ⟨generate_sound fuel S x,walk_complete S U cover fuel {1} {1}
    (by simp) (Subset.rfl) (mem_singleton_self _) ?_ (by omega) x⟩
  exact fun _ hx h => (h hx).elim

theorem generate_iff [Fintype M] (S : Finset M) {fuel : ℕ}
    (enough : Fintype.card M ≤ fuel) (x : M) :
    x ∈ generate fuel S ↔ x ∈ Subgroup.closure (S : Set M) :=
  generate_in S (U := univ) (fun _ _ => mem_univ _) (by simpa using enough) x

assert_kernel_only generate_sound
assert_kernel_only generate_in
assert_kernel_only generate_iff

end TetraStereo.Combinatorics.RingBoundary.Flex
