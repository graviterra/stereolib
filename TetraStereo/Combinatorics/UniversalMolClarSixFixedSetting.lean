import TetraStereo.Combinatorics.UniversalMolClarSixFixedHidden

/-! # Every low-order moment in the fixed-pair setting

Among singlets with the same Z law the only additional moments
through degree five in this setting are the XXZZ moments.
-/
namespace TetraStereo.Clar.Patch50.FixedPair
open Finset Six Quantum Cell Inertia.Letter
open scoped Classical
noncomputable section

def crosses : Finset (Sites Idx) := {Sum.inr 12,Sum.inr 19}

theorem crosses_card : crosses.card = 2 := by decide +kernel

theorem z_count {U T : Finset (Sites Idx)} (d : Disjoint U T) :
    other X (labels U T) = T.card := by
  unfold other
  congr 1
  ext i
  by_cases h : i ∈ U
  · simp [labels,h,disjoint_left.mp d h]
  by_cases k : i ∈ T <;> simp [labels,h,k]

variable {r s : ℕ} {A : Ens Space r} {B : Ens Space s}

def Local (A : Ens Space r) (B : Ens Space s) :=
  ∀ U T, U ⊆ crosses → Disjoint U T → weight (labels U T) ≤ 5 →
    read A (matrix (labels U T)) = read B (matrix (labels U T))

theorem Local.calibrated (h : Local A B) : Calibrated A B := by
  intro x y v
  apply h crosses [x,y].toFinset (Subset.refl _) (right_disjoint v.2.1 v.2.2)
  exact (pair_weight v).le.trans (by decide)

theorem Calibrated.local (h : Calibrated A B)
    (ha : Quantum.Invariant A) (hb : Quantum.Invariant B) (z : SameZ A B) : Local A B := by
  intro U T sub d low
  by_cases e : U.card = 0
  · rw [card_eq_zero.mp e]
    exact spectator_eq z T
  by_cases f : U.card = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp f
    rw [single_cancel ha,single_cancel hb]
  have p : U = crosses := eq_of_subset_of_card_le sub (by rw [crosses_card];omega)
  subst U
  have w : weight (labels crosses T) = 2 + T.card := by
    rw [labels_weight,card_union_of_disjoint d,crosses_card]
  by_cases k : T.card ≤ 1
  · exact even_readings ha hb z (by omega) (.inr (labels_real _ _))
  by_cases t : T.card = 3
  · have u : other X (labels crosses T) = 3 := (z_count d).trans t
    rw [ha.cancel (by decide) (.inr u),hb.cancel (by decide) (.inr u)]
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (show T.card = 2 by omega)
  have a : Sum.inr 12 ∉ ({x,y} : Finset (Sites Idx)) :=
    disjoint_left.mp d (by simp [crosses])
  have b : Sum.inr 19 ∉ ({x,y} : Finset (Sites Idx)) :=
    disjoint_left.mp d (by simp [crosses])
  simpa only [pairWord,observation,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,crosses]
    using h x y ⟨by simp [ne],by simpa using a,by simpa using b⟩

def Known (A : Ens Space r) (B : Ens Space s) := UpTo 3 A B ∧ Local A B

theorem keep : Preserves (Known center) (combine hidden) :=
  fun x h => ⟨h.three,(keep_calibrated x h).local (invariant_of_drawn (drawn _))
    (invariant_of_drawn (drawn _)) h.same⟩

assert_kernel_only Local.calibrated
assert_kernel_only Calibrated.local
assert_kernel_only keep
end
end TetraStereo.Clar.Patch50.FixedPair
