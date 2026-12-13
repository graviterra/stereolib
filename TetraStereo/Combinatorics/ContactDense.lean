import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
import TetraStereo.KernelOnly

/-! # Additive extension from a strict majority of a binary group

Averaging the four corners of a parallelogram produces three in the
given set. Making the corner opposite the missing one the base yields
a translated triple. This argument includes repeated directions.
A function preserving equal pair sums therefore has a unique additive
difference map, even for an arbitrary abelian target.
-/

namespace TetraStereo.Combinatorics.ContactDense

open Finset

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H]
  {S : Finset G} {f : G → H}

/-- The values outside S are immaterial. -/
def Respects (S : Finset G) (f : G → H) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a + b = c + d → f a + f b = f c + f d

omit [Fintype G] in
private theorem turn (binary : ∀ x : G, x + x = 0) (x u : G) :
    x + u + u = x := by rw [add_assoc, binary, add_zero]

/-- The four translates are counted with multiplicity. Strict majority
forces at least three hits, hence the desired translate of {0,u,v}. -/
theorem translated_triple (binary : ∀ x : G, x + x = 0)
    (dense : Fintype.card G < 2 * S.card) (u v : G) :
    ∃ x ∈ S, x + u ∈ S ∧ x + v ∈ S := by
  classical
  let hit := fun x => if x ∈ S then (1 : ℕ) else 0
  have total : (∑ x, hit x) = S.card := by
    have eq : univ.filter (fun x => x ∈ S) = S := by ext; simp
    simp only [hit, ← card_filter, eq]
  have shift (a : G) : (∑ x, hit (x + a)) = S.card :=
    (Fintype.sum_equiv (Equiv.addRight a) _ hit (fun _ => rfl)).trans total
  have many : ∃ x, 2 < hit x + hit (x + u) + hit (x + v) + hit (x + (u + v)) := by
    by_contra h
    have few (x : G) (_ : x ∈ univ) :
        hit x + hit (x + u) + hit (x + v) + hit (x + (u + v)) ≤ 2 :=
      le_of_not_gt fun bad => h ⟨x,bad⟩
    have le := sum_le_sum few
    simp only [sum_add_distrib, total, shift, sum_const, card_univ] at le
    change S.card + S.card + S.card + S.card ≤ Fintype.card G * 2 at le
    omega
  obtain ⟨x,hx⟩ := many
  rw [← add_assoc] at hx
  have corner :
      (x ∈ S ∧ x + u ∈ S ∧ x + v ∈ S) ∨
      (x + u ∈ S ∧ x ∈ S ∧ x + u + v ∈ S) ∨
      (x + v ∈ S ∧ x + u + v ∈ S ∧ x ∈ S) ∨
      (x + u + v ∈ S ∧ x + v ∈ S ∧ x + u ∈ S) := by
    by_cases a : x ∈ S <;> by_cases b : x + u ∈ S <;> by_cases c : x + v ∈ S <;>
      by_cases d : x + u + v ∈ S <;> simp [hit,a,b,c,d] at hx ⊢
  rcases corner with h | h | h | h
  · exact ⟨x,h⟩
  · exact ⟨x+u,h.1,by rw [turn binary]; exact h.2.1,h.2.2⟩
  · exact ⟨x+v,h.1,by rw [add_right_comm]; exact h.2.1,by rw [turn binary]; exact h.2.2⟩
  · exact ⟨x+u+v,h.1,by rw [add_right_comm, turn binary]; exact h.2.1,
      by rw [turn binary]; exact h.2.2⟩

/-- A single additive map realizes the increments of the given function
at every pair of its arguments in S. No normalization is required. -/
theorem increments (binary : ∀ x : G, x + x = 0)
    (dense : Fintype.card G < 2 * S.card) (respect : Respects S f) :
    ∃! F : G →+ H, ∀ u x, x ∈ S → x + u ∈ S → F u = f (x + u) - f x := by
  have pairs (u : G) : ∃ x ∈ S, x + u ∈ S := by
    obtain ⟨x,hx,hu,_⟩ := translated_triple binary dense u u
    exact ⟨x,hx,hu⟩
  choose p hp hpu using pairs
  let g := fun u => f (p u + u) - f (p u)
  have step (u x) (hx : x ∈ S) (hxu : x + u ∈ S) : g u = f (x + u) - f x := by
    have eq := respect _ (hpu u) _ hx _ hxu _ (hp u) (by
      rw [add_right_comm, add_right_comm x u, add_comm (p u) x])
    exact sub_eq_sub_iff_add_eq_add.mpr eq
  have add (u v : G) : g (u + v) = g u + g v := by
    obtain ⟨x,hx,hu,hv⟩ := translated_triple binary dense u v
    have back : x + v + v ∈ S := by rw [turn binary]; exact hx
    have across : x + v + (u + v) = x + u := by
      rw [add_comm u v, ← add_assoc, turn binary]
    rw [step u x hx hu, step v (x+v) hv back, step (u+v) (x+v) hv (across.symm ▸ hu),
      across, turn binary, sub_add_sub_cancel]
  let F : G →+ H := ⟨⟨g, by simp [g]⟩,add⟩
  refine ⟨F,step,fun L h => ?_⟩
  exact AddMonoidHom.ext fun u => h u (p u) (hp u) (hpu u)

/-- With zero fixed, preservation of all pair-sum relations on a dense
subset is equivalent to a unique additive extension to the whole group. -/
theorem extension_iff (binary : ∀ x : G, x + x = 0)
    (dense : Fintype.card G < 2 * S.card) (zero : (0 : G) ∈ S) :
    (f 0 = 0 ∧ Respects S f) ↔ ∃! F : G →+ H, ∀ x ∈ S, F x = f x := by
  constructor
  · rintro ⟨h0,respect⟩
    obtain ⟨F,hF,unique⟩ := increments binary dense respect
    refine ⟨F,fun x hx => ?_,fun L h => unique L ?_⟩
    · simpa [h0] using hF x 0 zero (by simpa using hx)
    · intro u x hx hxu
      rw [← h _ hxu, ← h _ hx, map_add, add_sub_cancel_left]
  · rintro ⟨F,h,_⟩
    refine ⟨(h _ zero).symm.trans (map_zero F),?_⟩
    intro a ha b hb c hc d hd eq
    rw [← h _ ha, ← h _ hb, ← h _ hc, ← h _ hd, ← map_add, eq, map_add]

/-- Subtype form for data supplied only on S. -/
theorem extend (binary : ∀ x : G, x + x = 0)
    (dense : Fintype.card G < 2 * S.card) (zero : (0 : G) ∈ S)
    (h : S → H) (h0 : h ⟨0,zero⟩ = 0)
    (respect : ∀ a b c d : S, a.val + b.val = c.val + d.val → h a + h b = h c + h d) :
    ∃! F : G →+ H, ∀ x : S, F x.val = h x := by
  classical
  let f := fun x => if hx : x ∈ S then h ⟨x,hx⟩ else 0
  have val (x : G) (hx : x ∈ S) : f x = h ⟨x,hx⟩ := dif_pos hx
  have good : Respects S f := by
    intro a ha b hb c hc d hd eq
    rw [val _ ha,val _ hb,val _ hc,val _ hd]
    exact respect _ _ _ _ eq
  obtain ⟨F,hF,unique⟩ := (extension_iff binary dense zero).mp ⟨(val _ zero).trans h0, good⟩
  exact ⟨F, fun x => (hF x x.property).trans (val _ x.property),
    fun L hL => unique L fun x hx => (hL ⟨x,hx⟩).trans (val _ hx).symm⟩

assert_kernel_only TetraStereo.Combinatorics.ContactDense.translated_triple
assert_kernel_only TetraStereo.Combinatorics.ContactDense.increments
assert_kernel_only TetraStereo.Combinatorics.ContactDense.extension_iff
assert_kernel_only TetraStereo.Combinatorics.ContactDense.extend

end TetraStereo.Combinatorics.ContactDense
