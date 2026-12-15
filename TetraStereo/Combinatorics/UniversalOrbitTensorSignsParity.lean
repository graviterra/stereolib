import TetraStereo.Combinatorics.UniversalOrbitTensorSignsRank
import Mathlib.Data.ZMod.Basic

/-!
# Disjoint parity fibres with identical continuation families

For two surjective additive readings the continuation sets of a
specified sum are exactly the fibres of the second reading. Changing
the specified sum permutes the assignment of these sets to rows.
In particular the two phases on three binary sites are disjoint yet
have the same support family and rank at every nontrivial split.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph.Parity

section Additive
variable {X Y A : Type} [AddCommGroup A] (u : X → A) (v : Y → A) (a : A)

def phase (x : X) (y : Y) := u x + v y = a

theorem phase_rect : Cut.Rect (phase u v a) := by
  intro x x' y y' h k l
  have e : u x = u x' := add_right_cancel (Eq.trans h (Eq.symm k))
  rw [phase,e]
  exact l

theorem phase_support (left : Function.Surjective u) (right : Function.Surjective v) :
    Cut.support (phase u v a) = Set.range (fun b : A => {y | v y = b}) := by
  ext s
  constructor
  · rintro ⟨_,x,rfl⟩
    exact ⟨a - u x,Set.ext fun y => by simp [phase,eq_sub_iff_add_eq,add_comm]⟩
  rintro ⟨b,rfl⟩
  obtain ⟨y,hy⟩ := right b
  obtain ⟨x,hx⟩ := left (a-b)
  exact ⟨⟨y,hy⟩,x,Set.ext fun z => by simp [phase,hx,sub_add_eq_add_sub,sub_eq_iff_eq_add]⟩

theorem phase_rank [Fintype X] [Fintype Y] (K : Type) [Field K]
    (left : Function.Surjective u) (right : Function.Surjective v) :
    (Cut.incidence (phase u v a) K).rank = Nat.card A := by
  have inj : Function.Injective (fun b : A => {y | v y = b}) := by
    intro b c e
    obtain ⟨y,hy⟩ := right b
    exact hy.symm.trans ((Set.ext_iff.mp e y).mp hy)
  rw [Cut.rank_eq _ K (phase_rect u v a),phase_support _ _ _ left right]
  exact (Nat.card_congr (Equiv.ofInjective _ inj)).symm

assert_kernel_only phase_rect
assert_kernel_only phase_support
assert_kernel_only phase_rank
end Additive

variable {n : ℕ}

def total (d : Fin n → Bool) : ZMod 2 := ∑ i, if d i then 1 else 0

def part (L : Fin n → Bool) (b : Bool) (d : Fin n → Bool) : ZMod 2 :=
  ∑ i, if L i = b ∧ d i = true then 1 else 0

def relation (L : Fin n → Bool) (t : ZMod 2) (x y : Fin n → Bool) :=
  total (splice L x y) = t

theorem split (L : Fin n → Bool) (t : ZMod 2) :
    relation L t = phase (part L true) (part L false) t := by
  funext x y
  unfold relation total phase part
  rw [← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases e : L i <;> simp [splice,e]

theorem part_onto (L : Fin n → Bool) {b} (h : ∃ i, L i = b) : Function.Surjective (part L b) := by
  obtain ⟨i,rfl⟩ := h
  intro c
  obtain rfl|rfl := (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) c
  · exact ⟨fun _ => false,by simp [part]⟩
  refine ⟨fun j => decide (j = i),?_⟩
  rw [part,Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [ne]
  simp

theorem rank (L : Fin n → Bool) (t : ZMod 2) (K : Type) [Field K]
    (left : ∃ i, L i = true) (right : ∃ j, L j = false) :
    (Cut.incidence (relation L t) K).rank = 2 := by
  rw [split,phase_rank _ _ _ K (part_onto L left) (part_onto L right),
    Nat.card_eq_fintype_card,ZMod.card]

theorem triene (L : Fin 3 → Bool) (K : Type) [Field K]
    (left : ∃ i, L i = true) (right : ∃ j, L j = false) :
    (∀ x y, ¬ (relation L 0 x y ∧ relation L 1 x y)) ∧
      Cut.support (relation L 0) = Cut.support (relation L 1) ∧
      (Cut.incidence (relation L 0) K).rank = 2 ∧
      (Cut.incidence (relation L 1) K).rank = 2 := by
  refine ⟨?_,?_,rank _ _ _ left right,rank _ _ _ left right⟩
  · rintro x y ⟨a,b⟩
    exact zero_ne_one (α := ZMod 2) (Eq.trans (Eq.symm a) b)
  simp only [split,phase_support _ _ _ (part_onto L left) (part_onto L right)]

assert_kernel_only split
assert_kernel_only part_onto
assert_kernel_only rank
assert_kernel_only triene
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph.Parity
