import TetraStereo.Combinatorics.UniversalMolClarSixPureSplit
import TetraStereo.Combinatorics.UniversalMolClarSixPureBridge

/-! # A shortest variable relative phase survives aggregation

At shorter distances the entire Hermitian pairing is fixed
across a family. On a shortest unlinked pair its real part
must vary unless a binary subdivision is already available.
-/
namespace TetraStereo.Clar.Six.Phases
open Finset Matching Pure
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}
  {a f g : Coeff E} {F : Set (Coeff E)} {p q u v : Drawing E}

structure Closest (F : Set (Coeff E)) (p q : Drawing E) : Prop where
  diff : ¬Linked F p q
  near : ∀ x y, distance x y < distance p q → Linked F x y

theorem closest (n : ¬Linked F p q) : ∃ x y, Closest F x y := by
  let S := univ.filter fun t : Drawing E × Drawing E => ¬Linked F t.1 t.2
  obtain ⟨t,k,e⟩ := S.exists_min_image (fun t => distance t.1 t.2)
    ⟨(p,q),mem_filter.mpr ⟨mem_univ _,n⟩⟩
  refine ⟨t.1,t.2,(mem_filter.mp k).2,?_⟩
  intro x y l
  by_contra h
  exact l.not_ge (e (x,y) (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem Closest.pin (h : Closest F p q) (l : Lengths a F) (x : f ∈ F) :
    coupling f (duo p q) = dot (f p) (f q) := by
  have ne : p ≠ q := by rintro rfl; exact h.diff (l.self p)
  apply pinned ne
  intro i j e
  by_cases s : i = p
  · exact .inl s
  by_cases t : i = q
  · exact .inr (.inl t)
  obtain ⟨m,n⟩ := between e s t
  refine .inr (.inr (.inl ((l.zero x).mpr ?_)))
  by_contra k
  exact h.diff (l.join k (h.near _ _ m) (h.near _ _ n).swap)

theorem Closest.moving (h : Closest F p q) (l : Lengths a F) (e : ¬Splits F) :
    ∃ f ∈ F, ∃ g ∈ F, coupling f (duo p q) ≠ coupling g (duo p q) := by
  obtain ⟨s,x,t,y,n⟩ := l.varies e h.diff
  exact ⟨s,x,t,y,by rw [h.pin l x,h.pin l y];exact n⟩

omit [Fintype I] [DecidableEq I] in
theorem Linked.dot_eq (h : Linked F p q) (x : f ∈ F) (y : g ∈ F) :
    dot (f p) (f q) = dot (g p) (g q) :=
  congrArg₂ (· + ·) (h _ x _ y) (h.swap _ x _ y)

omit [DecidableEq I] in
theorem moving_edge {d : Columns.Double E} (x : f ∈ F) (y : g ∈ F)
    (n : coupling f d ≠ coupling g d) :
    ∃ p q, duo p q = d ∧ ¬Linked F p q := by
  have k : aggregate f (fun _ : Fin 1 => g) d ≠ 0 := by
    rw [aggregate,Fintype.sum_unique]
    exact sub_ne_zero.mpr n
  obtain ⟨p,q,w,z⟩ := member k
  rw [gap,Fintype.sum_unique] at z
  exact ⟨p,q,w,fun h => z (sub_eq_zero.mpr (h.dot_eq x y))⟩

theorem Closest.impossible (h : Closest F p q) (l : Lengths a F) (n : ¬Linked F u v)
    (w : Bridge p q u v ∨ Bridge u v p q) : False := by
  have act {i j t} (e : ¬Linked F i j) (r : t = i ∨ t = j) : a t ≠ 0 := by
    rcases r with rfl|rfl
    · exact l.ne e
    exact l.ne (p := t) (q := i) (fun k => e k.swap)
  rcases w with ⟨_,t,r,x,y⟩|⟨d,t,r,x,y⟩
  · exact h.diff (l.join (act n r) (h.near _ _ x) (h.near _ _ y).swap)
  rw [d] at x y
  exact n (l.join (act h.diff r) (h.near _ _ x) (h.near _ _ y).swap)

assert_kernel_only Closest.moving
assert_kernel_only moving_edge
assert_kernel_only Closest.impossible
end
end TetraStereo.Clar.Six.Phases
