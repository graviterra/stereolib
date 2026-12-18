import TetraStereo.Combinatorics.UniversalMolResonancePhosphorus
import TetraStereo.Combinatorics.UniversalMolResonanceSigned

/-!
# Six distinct spin couplings with the same six P₄ bonds

Assign three fixed singly occupied orbitals to each phosphorus. The
assignment models twelve active spins, with any lone pairs held fixed.
The spectators pair on the triangle 12, 13, 23. Reassigning which of
the three orbitals at atom 0 couples to atoms 1, 2, 3 preserves the
atomic edge list exactly. This is a fixed-orbital spin model. The
parsed graph alone does not specify those orbitals or a physical state.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Orbitals
open Equiv Finset Signed Rebuild

abbrev Slot := Site ⊕ Site
abbrev Config := Slot → Bool

/-- Two separate banks of six slots. A permutation sends each right
slot to its unique left partner, so every orbital is used once. -/
def left : Slot → Tetrahedron.Site := Sum.elim (fun _ => 0) ![1,1,2]
def right : Slot → Tetrahedron.Site := Sum.elim ![1,2,3] ![2,3,3]
def couple (P : Drawing) : Perm Slot := sumCongr P 1

def order : List Slot :=
  (List.finRange 3).map Sum.inl ++ (List.finRange 3).map Sum.inr

def project (D : Perm Slot) :=
  order.map fun j => Tetrahedron.key (left (D j)) (right j)

theorem all_slots : order.Nodup ∧ ∀ j : Slot, j ∈ order := by
  refine ⟨by decide +kernel,?_⟩
  rintro (i | i) <;> simp [order]

theorem occupancy : ∀ a : Tetrahedron.Site,
    (order.filter fun j => left j == a).length +
    (order.filter fun j => right j == a).length = 3 := by decide +kernel

theorem all_bonds (P : Drawing) :
    project (couple P) = Tetrahedron.skeleton Tetrahedron.source := by
  rw [Tetrahedron.parsed]
  rfl

theorem faithful : Function.Injective couple := by
  intro P Q h
  apply Equiv.ext
  intro i
  exact Sum.inl.inj (show (Sum.inl (P i) : Slot) = Sum.inl (Q i) from
    DFunLike.congr_fun h (Sum.inl i))

theorem distinct :
    Function.Injective (couple ∘ five) ∧ ∀ i, couple (five i) ≠ couple 1 :=
  ⟨fun _ _ h => five_distinct.1 _ _ (faithful h),
   fun i h => five_distinct.2 i (faithful h)⟩

noncomputable section

/-- Tensoring with any fixed spectator matching preserves the relative
signs of all the terms. The right bits use the complemented convention. -/
theorem factor {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (P : Perm I) (Q : Perm J) (z w : I ⊕ J → Bool) :
    amp (sumCongr P Q) z w =
      amp P (z ∘ Sum.inl) (w ∘ Sum.inl) * amp Q (z ∘ Sum.inr) (w ∘ Sum.inr) := by
  have eq : w = z ∘ sumCongr P Q ↔
      w ∘ Sum.inl = (z ∘ Sum.inl) ∘ P ∧ w ∘ Sum.inr = (z ∘ Sum.inr) ∘ Q := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    rintro ⟨l,r⟩
    funext s
    cases s with
    | inl i => exact congrFun l i
    | inr j => exact congrFun r j
  simp only [amp,eq,card_filter,Fintype.sum_sum_type,Function.comp_apply,pow_add]
  split_ifs <;> simp_all

def vector {n : ℕ} (P : Fin n → Drawing) (a : Fin n → ℝ) (z w : Config) : ℝ :=
  ∑ i, a i * amp (couple (P i)) z w

theorem separate {n : ℕ} (P : Fin n → Drawing) (a : Fin n → ℝ) (z w : Config) :
    vector P a z w =
      state P a (z ∘ Sum.inl) (w ∘ Sum.inl) *
        amp (1 : Drawing) (z ∘ Sum.inr) (w ∘ Sum.inr) := by
  simp only [vector,couple,factor,state,sum_mul,mul_assoc]

theorem signed : vector five signs = vector single (fun _ => 1) := by
  funext z w
  rw [separate,separate,signed_identity]

theorem live : vector single (fun _ => 1) ≠ 0 := by
  intro eq
  have h := congrFun (congrFun eq (fun _ => false)) (fun _ => false)
  simp [vector,amp,Function.comp_def] at h

theorem shared {n : ℕ} (P : Fin n → Drawing) (a : Fin n → ℝ) (z : Config) :
    Shared (couple ∘ P) a z ↔ Shared P a (z ∘ Sum.inl) := by
  constructor
  · intro h i j hi hj
    funext k
    exact congrFun (h i j hi hj) (Sum.inl k)
  intro h i j hi hj
  funext k
  cases k with
  | inl k => exact congrFun (h i j hi hj) k
  | inr k => rfl

theorem different : (∀ z, Shared (couple ∘ single) (fun _ => 1) z) ∧
    (∀ z, Shared (couple ∘ five) signs z ↔ ∀ i, z (.inl i) = z (.inl 0)) ∧
    ∃ z, ¬ Shared (couple ∘ five) signs z := by
  refine ⟨fun z => (shared ..).mpr (single_shared _),fun z => (shared ..).trans
    (five_shared _),?_⟩
  refine ⟨fun j => decide (j = Sum.inl 0),?_⟩
  rw [shared,five_shared]
  intro h
  exact (by decide : false ≠ true) (h 1)

/-- The spectator bits stay free in both descriptions. The five-term
description forces the three bits at site zero to agree. -/
theorem counts :
    Nat.card {z : Config // Shared (couple ∘ single) (fun _ => 1) z} = 64 ∧
    Nat.card {z : Config // Shared (couple ∘ five) signs z} = 16 := by
  let oneTerm : {z : Config // Shared (couple ∘ single) (fun _ => 1) z} ≃ Config :=
    ⟨Subtype.val,fun z => ⟨z,different.1 z⟩,fun _ => rfl,fun _ => rfl⟩
  let fiveTerms : {z : Config // Shared (couple ∘ five) signs z} ≃ Bool × Bits :=
    ⟨fun z => (z.val (.inl 0),z.val ∘ Sum.inr),
      fun p => ⟨Sum.elim (fun _ => p.1) p.2, (different.2.1 _).mpr (fun _ => rfl)⟩,
      fun z => by
        apply Subtype.ext
        funext j
        cases j with
        | inl i => exact ((different.2.1 z.val).mp z.property i).symm
        | inr _ => rfl,
      fun _ => rfl⟩
  rw [Nat.card_congr oneTerm,Nat.card_congr fiveTerms]
  norm_num [Nat.card_eq_fintype_card,Config,Slot,Bits,Site,Fintype.card_fun,Fintype.card_sum]

assert_kernel_only all_slots
assert_kernel_only occupancy
assert_kernel_only all_bonds
assert_kernel_only faithful
assert_kernel_only distinct
assert_kernel_only factor
assert_kernel_only separate
assert_kernel_only signed
assert_kernel_only live
assert_kernel_only shared
assert_kernel_only different
assert_kernel_only counts
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Orbitals
