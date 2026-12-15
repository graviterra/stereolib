import TetraStereo.Combinatorics.UniversalPathExchange
import TetraStereo.Combinatorics.UniversalPathReachCore

/-! # Which carbons can influence a patch of short atom readings?

Replace each H endpoint of a positive-length walk by either carbon
neighbor of its parent, using the first or last step already charged.
A single H uses a set of diameter at most two. -/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Exchange
open HexagonStrip Atlas.Height Reach
noncomputable section

variable {I : Type}

def bond (E : I → I → Prop) (x y : Atom I) :=
  match x.2, y.2 with
  | none, none => E x.1 y.1
  | none, some _ | some _, none => x.1 = y.1
  | some _, some _ => False

variable {l r : I → I} {E : I → I → Prop} {i j : I} {x y : Atom I} {d : ℕ}

structure Backbone (E : I → I → Prop) (l r : I → I) : Prop where
  sym : ∀ a b, E a b → E b a
  first : ∀ a, E a (l a)
  last : ∀ a, E a (r a)

theorem bond_sym (s : ∀ a b, E a b → E b a) (x y : Atom I) (h : bond E x y) :
    bond E y x := by
  rcases x with ⟨a,_|_⟩ <;> rcases y with ⟨b,_|_⟩ <;> simp [bond] at *
  · exact s _ _ h
  · exact h.symm
  exact h.symm

variable (g : Backbone E l r)
include g

theorem uses_star (hi : uses l r x i) : Star E x.1 i := by
  rcases hi with u | ⟨_,u|u⟩
  · exact .inl u
  · exact .inr (u ▸ g.first _)
  exact .inr (u ▸ g.last _)

private theorem adjacent (edge : bond E x y) (hi : uses l r x i) (hj : uses l r y j) :
    Star E i j := by
  have left := star_sym g.sym (uses_star g hi)
  have right := uses_star g hj
  rcases x with ⟨a,_|_⟩ <;> rcases y with ⟨b,_|_⟩ <;>
    simp only [uses,bond,ne_eq,not_true_eq_false,false_and,or_false] at *
  · exact .inr (hi ▸ hj ▸ edge)
  · rw [← hi,edge]; exact right
  · rw [← hj,← edge]; exact left

private theorem path_support {n : ℕ} {w : ℕ → Atom I} (walk : Walk (bond E) w n)
    (hi : uses l r (w 0) i) (hj : uses l r (w n) j) (bound : n ≤ d) (two : 2 ≤ d) :
    Near (Star E) d i j := by
  by_cases zero : n = 0
  · subst n
    refine ⟨2,two,fun k => if k = 0 then i else if k = 1 then (w 0).1 else j,
      ?_,.inl ⟨rfl,rfl⟩⟩
    intro k hk
    interval_cases k
    · exact star_sym g.sym (uses_star g hi)
    exact uses_star g hj
  let u (k : ℕ) := if k = 0 then i else if k = n then j else (w k).1
  have chosen (k : ℕ) : uses l r (w k) (u k) := by
    unfold u
    split
    next eq => subst k; exact hi
    split
    next eq => subst k; exact hj
    exact .inl rfl
  exact ⟨n,bound,u,fun k hk => adjacent g (walk k hk) (chosen _) (chosen _),
    .inl ⟨by simp [u],by simp [u,zero]⟩⟩

theorem support (two : 2 ≤ d) (h : Near (bond E) d x y)
    (hi : uses l r x i) (hj : uses l r y j) : Near (Star E) d i j := by
  obtain ⟨n,le,w,walk,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact path_support g walk hi hj le two
  obtain ⟨k,a,v,b,ends⟩ := path_support g walk hj hi le two
  exact ⟨k,a,v,b,or_comm.mp ends⟩

theorem local_exchange {p : I → V} (f h : I → Bool) (ρ : ℝ) (two : 2 ≤ d)
    (far : ∀ i j, Near (Star E) d i j → p i 2 ≠ 0 → p j 2 ≠ 0 → i = j)
    (W : Set (Atom I)) (close : ∀ x ∈ W, ∀ y ∈ W, Near (bond E) d x y) :
    Patch l r (flipped p f) (flipped p h) W ρ :=
  patch l r f h W ρ fun x hx y hy i j a b => far i j (support g two (close x hx y hy) a b)

assert_kernel_only support
assert_kernel_only local_exchange
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Exchange
