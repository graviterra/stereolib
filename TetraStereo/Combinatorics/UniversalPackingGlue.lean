import TetraStereo.Combinatorics.UniversalPackingLocal

/-!
# One common placement, including arbitrary interactions between bridges

Check that every tag decodes, even when there are no observations. The
joint result at fixed parameters is a unique placement. No running
intersection condition or restriction on the graph of observations.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open UniversalStereo UniversalCarbon
variable {J B : Type}

variable [DecidableEq J] [DecidableEq B]
  (r : B → Arms J) (bs : List B) (atoms : List (Site J B)) (cs : List (Constraint (Site J B)))

def available : Formula (Name J B) := .all bs fun x => localTest r (.live x)

def observed : Formula (Name J B) :=
  .and (.all atoms fun i => .all (atoms.filter fun j => decide (i ≠ j))
    fun j => localTest r (.apart i j)) (.all cs fun c => localTest r (.ask c))

def joint := (available r bs).and (observed r atoms cs)

theorem available_iff (full : ∀ x, x ∈ bs) (ρ : Name J B → ℝ) :
    (available r bs).Holds ρ ↔ ∃ p, Reads r ρ p := by
  simp only [available,Formula.holds_all,localTest_iff]
  constructor
  · intro h
    have each (x : B) : ∃ z, (r x).Read (anchor ρ) (tag ρ x) z := by
      obtain ⟨p,_,g,_⟩ := h x (full x)
      exact ⟨_,g x ((Query.mem _ _).mpr (by simp [Query.sites]))⟩
    choose z hz using each
    exact ⟨Sum.elim (anchor ρ) z,fun _ => rfl,hz⟩
  rintro ⟨p,h⟩ x _
  exact ⟨p,h.1,fun y _ => h.2 y,trivial⟩

theorem observed_iff (all : ∀ i, i ∈ atoms) {ρ : Name J B → ℝ} {p : Site J B → V}
    (h : Reads r ρ p) :
    (observed r atoms cs).Holds ρ ↔ Realizes cs p := by
  simp only [observed,Formula.Holds,Formula.holds_all,List.mem_filter,decide_eq_true_eq,
    all,true_and,true_implies,Reads.test r h,Query.Holds,Realizes]
  exact and_congr_left' ⟨fun g i j e => by_contra (fun n => g i j n e),
    fun g i j n => g.ne n⟩

theorem joint_iff (full : ∀ x, x ∈ bs) (all : ∀ i, i ∈ atoms) (ρ : Name J B → ℝ) :
    (joint r bs atoms cs).Holds ρ ↔ ∃! p, Reads r ρ p ∧ Realizes cs p := by
  rw [joint,Formula.Holds,available_iff r bs full]
  constructor
  · rintro ⟨⟨p,h⟩,g⟩
    exact ⟨p,⟨h,(observed_iff r atoms cs all h).mp g⟩,fun _ hr => Reads.unique r hr.1 h⟩
  rintro ⟨p,⟨h,g⟩,_⟩
  exact ⟨⟨p,h⟩,(observed_iff r atoms cs all h).mpr g⟩

assert_kernel_only available_iff
assert_kernel_only observed_iff
assert_kernel_only joint_iff
end TetraStereo.Combinatorics.Universal.Packing
