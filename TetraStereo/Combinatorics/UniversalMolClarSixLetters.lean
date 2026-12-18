import TetraStereo.Combinatorics.UniversalMolClarSixSplit

/-! # Support sizes, physical signs, and the single-X selection rule -/
namespace TetraStereo.Clar.Six
open Finset Inertia Letter Quantum
open scoped Classical
noncomputable section

variable {J I : Type*} [DecidableEq J] [Fintype J] {r s : ℕ}

omit [Fintype J] in
theorem labels_real (U T : Finset J) : RealWord (labels U T) := by
  intro i
  unfold labels
  split_ifs <;> decide

theorem labels_weight (U T : Finset J) : weight (labels U T) = (U ∪ T).card := by
  unfold weight
  congr 1
  ext i
  by_cases a : i ∈ U <;> by_cases b : i ∈ T <;> simp [labels,a,b]

theorem single_cancel {A : Ens (Spin J) r} (h : Quantum.Invariant A)
    (a : J) (T : Finset J) : read A (matrix (labels {a} T)) = 0 := by
  apply h.cancel (a := Z) (by decide)
  left
  have e : univ.filter (fun i => labels {a} T i ≠ one ∧ labels {a} T i ≠ Z) = {a} := by
    ext i
    by_cases t : i ∈ T <;> by_cases m : i = a <;> simp [labels,t,m]
  rw [other,e,card_singleton]

theorem spectator_eq {A : Ens (Spin J) r} {B : Ens (Spin J) s}
    (h : SameZ A B) (T : Finset J) :
    read A (matrix (labels ∅ T)) = read B (matrix (labels ∅ T)) := by
  apply h.agree (diagonal_matrix _)
  intro i
  by_cases t : i ∈ T <;> simp [labels,t]

def rightSide : Sites I → Bool := Sum.elim (fun _ => false) (fun _ => true)

def spectatorSign (L : List (Sites I)) := character L rightSide

variable [DecidableEq I]

def observation (a b : I) (L : List (Sites I)) :=
  labels {Sum.inr a,Sum.inr b} L.toFinset

variable {L : List (Sites I)} {a b : I}

theorem right_disjoint (na : Sum.inr a ∉ L) (nb : Sum.inr b ∉ L) :
    Disjoint ({Sum.inr a,Sum.inr b} : Finset (Sites I)) L.toFinset := by
  simp [na,nb]

variable [Fintype I]

theorem sign_labels {U : Finset (Sites I)} (nd : L.Nodup)
    (d : Disjoint U L.toFinset) (right : ∀ i, Sum.inl i ∉ U) :
    gaugeSign (labels U L.toFinset) = spectatorSign L := by
  rw [spectatorSign,←char_prod nd]
  apply prod_congr rfl
  intro i _
  by_cases u : i ∈ U
  · have t := disjoint_left.mp d u
    rw [labels,if_pos u,siteSign,if_neg t]
    cases i with
    | inl i => exact (right i u).elim
    | inr i => simp [gauge,factor]
  rw [labels,if_neg u,siteSign]
  cases i <;> split <;> simp [gauge,factor,polarity,rightSide]

theorem sign_z (nd : L.Nodup) :
    gaugeSign (labels ∅ L.toFinset) = spectatorSign L :=
  sign_labels nd (by simp) (by simp)

theorem sign_pair (nd : L.Nodup) (na : Sum.inr a ∉ L) (nb : Sum.inr b ∉ L) :
    gaugeSign (observation a b L) = spectatorSign L :=
  sign_labels nd (right_disjoint na nb) (by simp)

theorem weight_pair (nd : L.Nodup) (ab : a ≠ b) (na : Sum.inr a ∉ L) (nb : Sum.inr b ∉ L) :
    weight (observation a b L) = 2 + L.length := by
  rw [observation,labels_weight,card_union_of_disjoint (right_disjoint na nb),
    List.toFinset_card_of_nodup nd]
  simp [ab]

assert_kernel_only single_cancel
assert_kernel_only sign_pair
assert_kernel_only weight_pair
end
end TetraStereo.Clar.Six
