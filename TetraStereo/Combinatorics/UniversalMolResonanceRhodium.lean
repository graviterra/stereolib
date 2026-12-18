import TetraStereo.Combinatorics.UniversalMolResonancePhosphorusOrbitals

/-!
# An eight-nucleus ring-edge model of [Rh₆C(CO)₁₃]²⁻

Structural input: https://doi.org/10.1039/DT9810000717 . Use all
twelve edges of the distorted Rh octahedron as skeletal contacts.
Opposite pairs in our numbering are 03, 14, 25. Site 6 is the central
carbide. Site 7 is the carbon of one carbonyl bridging edge 01.

Model assumptions: six ¹⁰³Rh and two ¹³C nuclei carry spin ½. Choose
the other C and O nuclei to have spin zero. The graph below retains
only the eight spin sites. No path through an omitted atom is an edge.
We exhibit a subset of the allowed singlet pairings. This is neither
an isotope-preparation report nor an assignment of an eigenstate.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Rhodium
open Equiv Finset Signed Rebuild

abbrev Atom := Fin 8
abbrev Slot := Site ⊕ Unit
abbrev Config := Slot → Bool

def edges : List (Atom × Atom) :=
  [(0,1),(0,2),(0,4),(0,5),(1,2),(1,3),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5),
   (0,6),(1,6),(2,6),(3,6),(4,6),(5,6),(0,7),(1,7)]

def ring (a b : Atom) : Prop :=
  (min a b,max a b) ∈ edges ∧ ∃ c : Atom, c ≠ a ∧ c ≠ b ∧
    (min a c,max a c) ∈ edges ∧ (min b c,max b c) ∈ edges

def left : Slot → Atom := Sum.elim ![2,5,6] (fun _ => 0)
def right : Slot → Atom := Sum.elim ![1,3,4] (fun _ => 7)
def slots : List Slot := [.inl 0,.inl 1,.inl 2,.inr ()]
def couple (P : Drawing) : Perm Slot := sumCongr P 1

theorem all_slots : slots.Nodup ∧ ∀ j : Slot, j ∈ slots := by
  refine ⟨by decide +kernel,?_⟩
  rintro (i | j)
  · fin_cases i <;> simp [slots]
  · cases j
    simp [slots]

/-- Exactly one slot for each nucleus, including the two spectator sites. -/
theorem partition :
    (slots.map left ++ slots.map right).Nodup ∧
    ∀ a : Atom, a ∈ slots.map left ++ slots.map right := by decide +kernel

theorem cross : ∀ i j : Site, ring (left (.inl i)) (right (.inl j)) := by
  unfold ring
  decide +kernel

/-- Every right slot has a distinct left partner by construction.
All four pairs are direct edges, each one in a three-site cycle. -/
theorem legal (P : Drawing) : ∀ j, ring (left (couple P j)) (right j) := by
  rintro (j | ⟨⟩)
  · exact cross (P j) j
  · exact (show ring 0 7 by unfold ring; decide +kernel)

/-- The partner table records an atom label for each right-hand nucleus. -/
def partners (P : Drawing) := left ∘ couple P

theorem faithful : Function.Injective partners := by
  intro P Q h
  apply Equiv.ext
  intro i
  have inj : ∀ j k : Site, left (.inl j) = left (.inl k) → j = k := by decide +kernel
  exact inj _ _ (congrFun h (.inl i))

theorem distinct :
    Function.Injective (partners ∘ five) ∧ ∀ i, partners (five i) ≠ partners 1 :=
  ⟨fun _ _ h => five_distinct.1 _ _ (faithful h),
   fun i h => five_distinct.2 i (faithful h)⟩

noncomputable section

def vector {n : ℕ} (P : Fin n → Drawing) (a : Fin n → ℝ) (z w : Config) : ℝ :=
  ∑ i, a i * amp (couple (P i)) z w

theorem separate {n : ℕ} (P : Fin n → Drawing) (a : Fin n → ℝ) (z w : Config) :
    vector P a z w =
      state P a (z ∘ Sum.inl) (w ∘ Sum.inl) *
        amp (1 : Perm Unit) (z ∘ Sum.inr) (w ∘ Sum.inr) := by
  simp only [vector,couple,Orbitals.factor,state,sum_mul,mul_assoc]

theorem signed : vector five signs = vector single (fun _ => 1) := by
  funext z w
  rw [separate,separate,signed_identity]

theorem live : vector single (fun _ => 1) ≠ 0 := by
  intro eq
  have h := congrFun (congrFun eq (fun _ => false)) (fun _ => false)
  simp [vector,amp,Function.comp_def] at h

theorem common (z : Config) :
    Shared (couple ∘ five) signs z ↔ ∀ i, z (.inl i) = z (.inl 0) := by
  refine Iff.trans ?_ (five_shared (z ∘ Sum.inl))
  constructor
  · intro h i j hi hj
    funext k
    exact congrFun (h i j hi hj) (Sum.inl k)
  intro h i j hi hj
  funext k
  cases k with
  | inl k => exact congrFun (h i j hi hj) k
  | inr k => rfl

theorem counts :
    Nat.card {z : Config // Shared (couple ∘ single) (fun _ => 1) z} = 16 ∧
    Nat.card {z : Config // Shared (couple ∘ five) signs z} = 4 := by
  let oneTerm : {z : Config // Shared (couple ∘ single) (fun _ => 1) z} ≃ Config :=
    ⟨Subtype.val,fun z => ⟨z,fun _ _ _ _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩
  let fiveTerms : {z : Config // Shared (couple ∘ five) signs z} ≃ Bool × Bool :=
    ⟨fun z => (z.val (.inl 0),z.val (.inr ())),
      fun p => ⟨Sum.elim (fun _ => p.1) (fun _ => p.2), (common _).mpr (fun _ => rfl)⟩,
      fun z => by
        apply Subtype.ext
        funext j
        cases j with
        | inl i => exact ((common z.val).mp z.property i).symm
        | inr _ => rfl,
      fun _ => rfl⟩
  rw [Nat.card_congr oneTerm,Nat.card_congr fiveTerms]
  norm_num [Nat.card_eq_fintype_card,Config,Slot,Site,Fintype.card_fun,Fintype.card_sum]

assert_kernel_only all_slots
assert_kernel_only partition
assert_kernel_only cross
assert_kernel_only legal
assert_kernel_only faithful
assert_kernel_only distinct
assert_kernel_only separate
assert_kernel_only signed
assert_kernel_only live
assert_kernel_only common
assert_kernel_only counts
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Rhodium
