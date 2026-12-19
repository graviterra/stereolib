import TetraStereo.Combinatorics.UniversalRingBoundaryOutput

/-!
# The number of labelled representatives is a function of the reading

The global multiplicity uses every labelled table in a fiber of the
sensor. For a family stable under allowed relabellings they are all
feasible whenever the reading itself is feasible.
-/
namespace TetraStereo.Combinatorics.RingBoundary
open Universal.Choice.Orbit Equiv Filter Set Topology
noncomputable section
open scoped Classical

variable {I Y : Type} [Fintype I] [DecidableEq I] (m : Marking I)
  (S : Set (Table I)) {read : Table I → Y}

def labelCount (read : Table I → Y) (y : Y) := {E | read E = y}.ncard

theorem label_formula (h : Faithful m read) (D : S) :
    labelCount read (read D.val) * (fixes m S D).card = (groupList m).card := by
  let A : Set (Table I) := Set.univ
  let z : A := ⟨0,mem_univ _⟩
  let E : A := ⟨D.val,mem_univ _⟩
  have zero : fixes m A z = groupList m := by
    ext g
    simp [mem_fixes,groupList,z,Preserved]
  have same : fixes m A E = fixes m S D := by
    ext g
    simp only [mem_fixes,E]
  have sub : fixes m A E ⊆ fixes m A z := by
    intro g hg
    exact (mem_fixes _ _ _ _).mpr ⟨((mem_fixes _ _ _ _).mp hg).1,fun _ _ => rfl⟩
  have eq : {F | read F = read D.val} =
      ((fixes m A z).image (fun g => relabel g E.val) : Set (Table I)) := by
    ext F
    rw [Set.mem_setOf_eq,eq_comm,h D.val F,Finset.mem_coe,Finset.mem_image]
    simp [mem_fixes,z,E,Preserved]
  unfold labelCount
  rw [eq,Set.ncard_coe_finset,← same,← zero]
  exact multiplicity m A z E sub

theorem label_pos (h : Faithful m read) (D : S) : 0 < labelCount read (read D.val) := by
  have ne : 0 < (groupList m).card :=
    Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Allowed.refl m⟩⟩
  rw [← label_formula m S h D] at ne
  exact Nat.pos_of_ne_zero fun e => (by rw [e,zero_mul] at ne; exact lt_irrefl _ ne)

theorem count_eq_iff (h : Faithful m read) (D E : S) :
    labelCount read (read E.val) = labelCount read (read D.val) ↔
      (fixes m S E).card = (fixes m S D).card := by
  have eq := (label_formula m S h E).trans (label_formula m S h D).symm
  constructor
  · intro e
    rw [e] at eq
    exact Nat.eq_of_mul_eq_mul_left (label_pos m S h D) eq
  · intro e
    rw [e] at eq
    have pos : 0 < (fixes m S D).card := Finset.card_pos.mpr
      ⟨_,(mem_fixes _ _ _ _).mpr ⟨Allowed.refl m,fun _ _ => rfl⟩⟩
    exact Nat.eq_of_mul_eq_mul_right pos eq

theorem locally_ratio (h : Faithful m read) (D : S) :
    ∀ᶠ E in 𝓝 D, labelCount read (read E.val) =
      labelCount read (read D.val) * (copies m S D E).card := by
  filter_upwards [locally_multiplicity m S D] with E ratio
  have pos : 0 < (fixes m S E).card := Finset.card_pos.mpr
    ⟨_,(mem_fixes _ _ _ _).mpr ⟨Allowed.refl m,fun _ _ => rfl⟩⟩
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [mul_assoc]
  change _ = _ * (((fixes m S D).image (fun g => relabel g E.val)).card * _)
  rw [ratio,label_formula m S h E,label_formula m S h D]

theorem count_change (h : Faithful m read) (D : S) :
    Emerges m S D ↔ ∃ᶠ E in 𝓝 D, labelCount read (read E.val) ≠ labelCount read (read D.val) := by
  rw [← boundary_iff]
  have out : D ∉ below (fixes m S) (fixes m S D).card := lt_irrefl (fixes m S D).card
  rw [frontier,Set.mem_diff,and_iff_left (fun e => out (interior_subset e)),mem_closure_iff_frequently]
  simp only [below,Set.mem_setOf_eq,ne_eq,count_eq_iff m S h]
  constructor
  · intro freq
    exact freq.mono fun _ lt => lt.ne
  intro freq
  exact (freq.and_eventually (locally_subset (fixes m S) (closed_fixes m S) D)).mono
    fun _ p => lt_of_le_of_ne (Finset.card_le_card p.2) p.1

assert_kernel_only label_formula
assert_kernel_only label_pos
assert_kernel_only count_eq_iff
assert_kernel_only locally_ratio
assert_kernel_only count_change

end
end TetraStereo.Combinatorics.RingBoundary
