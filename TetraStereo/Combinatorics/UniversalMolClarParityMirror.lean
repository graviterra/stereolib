import TetraStereo.Combinatorics.UniversalMolClarParityGrid

/-! # Reflections preserve the cubical weights

Reflect any subset of the coordinate axes. On reflected axes,
the low and high facets are exchanged. The recursive cochain
takes the same value whenever the vertex colors correspond.
-/
namespace TetraStereo.Clar.Parity
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} {N : ℕ} {p x : Node ι} {S R : Finset ι} {i : ι}
  {c : Paint ι}

def rev (R : Finset ι) (N : ℕ) (x : Node ι) : Node ι :=
  fun j => if j ∈ R then N - x j else x j

def mirror (R : Finset ι) (N : ℕ) (S : Finset ι) (p : Node ι) : Node ι :=
  fun j => if j ∈ R then N - p j - (if j ∈ S then 1 else 0) else p j

theorem rev_rev (R : Finset ι) (h : ∀ j, x j ≤ N) : rev R N (rev R N x) = x := by
  funext j
  have := h j
  unfold rev;split_ifs <;> omega

theorem InGrid.mirror (m : InGrid N S p) (R) : InGrid N S (Parity.mirror R N S p) := by
  intro j
  have := m j
  unfold Parity.mirror;split_ifs at * <;> omega

theorem mirror_mirror (R : Finset ι) (m : InGrid N S p) :
    mirror R N S (mirror R N S p) = p := by
  funext j
  have := m j
  unfold mirror;split_ifs at * <;> omega

theorem Vertex.rev (h : Vertex S p x) (m : InGrid N S p) (R) :
    Vertex S (mirror R N S p) (Parity.rev R N x) := by
  intro j
  have k := h j
  have u := m j
  unfold Parity.rev mirror
  by_cases v : j ∈ R
  · rw [if_pos v,if_pos v]
    by_cases b : j ∈ S
    · rw [if_pos b] at u ⊢
      simp only [b,true_and] at k ⊢
      omega
    rw [if_neg b]
    exact .inl (by have := k.resolve_right (fun t => b t.1);omega)
  rw [if_neg v,if_neg v];exact k

theorem mirror_low (m : InGrid N S p) (h : i ∈ S) (R) :
    mirror R N (S.erase i) p =
      if i ∈ R then up (mirror R N S p) i else mirror R N S p := by
  funext j
  by_cases e : j = i
  · subst j
    have t := m i
    rw [if_pos h] at t
    by_cases v : i ∈ R <;> simp [mirror,up,v,h];omega
  split <;> simp [mirror,up,e]

theorem mirror_high (m : InGrid N S p) (h : i ∈ S) (R) :
    mirror R N (S.erase i) (up p i) =
      if i ∈ R then mirror R N S p else up (mirror R N S p) i := by
  funext j
  by_cases e : j = i
  · subst j
    have t := m i
    rw [if_pos h] at t
    by_cases v : i ∈ R <;> simp [mirror,up,v,h];omega
  split <;> simp [mirror,up,e]

theorem good_mirror (m : InGrid N S p)
    (h : ∀ x, Vertex S p x → c (rev R N x) = c x) (L) :
    Good c L S (mirror R N S p) ↔ Good c L S p := by
  constructor
  · intro g x k
    rw [← h x k]
    exact g _ (k.rev m R)
  intro g x k
  have v := k.rev (m.mirror R) R
  rw [mirror_mirror _ m] at v
  have b := h _ v
  rw [rev_rev _ ((m.mirror R).vertex k)] at b
  rw [b]
  exact g _ v

theorem weight_mirror (m : InGrid N S p)
    (h : ∀ x, Vertex S p x → c (rev R N x) = c x) (L) :
    weight c L S (mirror R N S p) = weight c L S p := by
  induction L generalizing S p with
  | nil => simp only [weight,good_mirror m h]
  | cons i L ih =>
    simp only [weight,good_mirror m h]
    split
    · apply sum_congr rfl
      intro j hj
      have l := ih (m.low j) (fun x z => h _ z.low)
      have r := ih (m.high hj) (fun x z => h _ (z.high hj))
      rw [mirror_low m hj] at l
      rw [mirror_high m hj] at r
      by_cases t : j ∈ R
      · rw [if_pos t] at l r
        rw [l,r,add_comm]
      rw [if_neg t] at l r
      rw [l,r]
    rfl

assert_kernel_only weight_mirror
end
end TetraStereo.Clar.Parity
