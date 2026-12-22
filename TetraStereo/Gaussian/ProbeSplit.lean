import Mathlib.Algebra.Module.End
import Mathlib.Data.Set.Image

/-!
# Graviterra — a graph probe in an internal direct sum

The projection P selects the first half. The partial map T vanishes
on the second half and carries the first half bijectively onto it.
The graph is a subset of the original group. These identities do not
require choosing a complement to a limiting quotient after the fact.
-/

noncomputable section
namespace Graviterra.Probe

open Set Function

variable {V : Type} [AddCommGroup V]

def window (P T : AddMonoid.End V) : Set V := {x | x - P x = T x}

def Complements (X Y : Set V) : Prop :=
  X ∩ Y = {0} ∧ ∀ z, ∃ x ∈ X, ∃ y ∈ Y, x + y = z

structure Split (P T : AddMonoid.End V) : Prop where
  pp : ∀ x, P (P x) = P x
  pt : ∀ x, P (T x) = 0
  tp : ∀ x, T (P x) = T x
  test : ∀ x, T x = 0 → P x = 0
  cover : ∀ y, P y = 0 → ∃ x, T x = y

variable {P T D : AddMonoid.End V}

theorem of_swap (hp : P * P = P) (hd : Bijective D) (hs : P * D + D * P = D) :
    Split P (D * P) := by
  have p (x : V) : P (P x) = P x := DFunLike.congr_fun hp x
  have s (x : V) : P (D x) + D (P x) = D x := DFunLike.congr_fun hs x
  refine ⟨p,fun x => ?_,fun x => congrArg D (p x),fun _ h => hd.1 (h.trans (map_zero D).symm),?_⟩
  · have e := s (P x)
    rw [p] at e
    exact add_right_cancel (e.trans (zero_add _).symm)
  intro y hy
  obtain ⟨x,rfl⟩ := hd.2 y
  have e := s x
  rw [hy,zero_add] at e
  exact ⟨x,e⟩

theorem Split.kill (s : Split P T) {x} (h : P x = 0) : T x = 0 := by
  rw [← s.tp,h,map_zero]

theorem Split.graph (s : Split P T) :
    window P T = (fun x => x + T x) '' {x | P x = x} := by
  ext x
  constructor
  · intro hx
    refine ⟨P x,s.pp x,?_⟩
    change P x + T (P x) = x
    rw [s.tp,add_comm]
    exact (sub_eq_iff_eq_add.mp hx).symm
  rintro ⟨y,hy,rfl⟩
  change P y = y at hy
  change y + T y - P (y + T y) = T (y + T y)
  rw [map_add,s.pt,hy,add_zero,map_add,s.kill (s.pt _),add_zero,add_sub_cancel_left]

#print axioms of_swap
#print axioms Split.graph

end Graviterra.Probe
