import TetraStereo.Combinatorics.UniversalMolClarParityCanonical

/-! # Cancellation across a finite grid

Translate the base of a facet by one grid interval along its
normal. This matches the two occurrences of each internal facet,
leaving precisely the facets at the two ends of each axis.
-/
namespace TetraStereo.Clar.Parity
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} {N : ℕ} {p x : Node ι} {S : Finset ι} {i : ι}

def InGrid (N : ℕ) (S : Finset ι) (p : Node ι) :=
  ∀ j, p j + (if j ∈ S then 1 else 0) ≤ N

theorem InGrid.low (m : InGrid N S p) (i : ι) : InGrid N (S.erase i) p := by
  intro j
  have t := m j
  simp only [mem_erase]
  split_ifs at * <;> first | omega | tauto

theorem InGrid.high (m : InGrid N S p) (h : i ∈ S) : InGrid N (S.erase i) (up p i) := by
  intro j
  by_cases k : j = i
  · subst j
    simpa [h] using m i
  rw [up_other _ k]
  exact m.low i j

theorem InGrid.vertex (m : InGrid N S p) (h : Vertex S p x) : ∀ j, x j ≤ N := by
  intro j
  have t := m j
  rcases h j with e | ⟨v,e⟩
  · omega
  rw [if_pos v] at t
  omega

def down (p : Node ι) (i : ι) : Node ι := fun j => if j = i then p j - 1 else p j

variable [Fintype ι]

def roots (ι : Type*) [Fintype ι] (N : ℕ) : Finset (Node ι) :=
  Fintype.piFinset (fun _ => range N)

theorem in_roots : p ∈ roots ι N ↔ ∀ j, p j < N := by simp [roots,Fintype.mem_piFinset]

theorem grid (m : p ∈ roots ι N) : InGrid N univ p :=
  fun j => by simpa using in_roots.mp m j

theorem inside_sum (w : Node ι → ZMod 2) (N : ℕ) (i : ι) :
    (∑ p ∈ roots ι N with ¬p i + 1 = N, w (up p i)) =
      ∑ p ∈ roots ι N with ¬p i = 0, w p := by
  refine sum_nbij' (fun p => up p i) (fun p => down p i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p h
    obtain ⟨m,r⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨in_roots.mpr ?_,by simp⟩
    intro j
    have b := in_roots.mp m j
    change up p i j < N
    by_cases e : j = i
    · subst j;rw [up_same];omega
    rw [up_other _ e];exact b
  · intro p h
    obtain ⟨m,r⟩ := mem_filter.mp h
    have a := in_roots.mp m i
    refine mem_filter.mpr ⟨in_roots.mpr ?_,by simp [down];omega⟩
    intro j
    have b := in_roots.mp m j
    simp only [down];split <;> omega
  · intro p _
    funext j
    by_cases k : j = i <;> simp [up,down,k]
  intro p h
  have r := (mem_filter.mp h).2
  funext j
  by_cases k : j = i
  · subst j;simp [up,down];omega
  simp [up,down,k]

theorem ends (w : Node ι → ZMod 2) (N : ℕ) (i : ι) :
    ∑ p ∈ roots ι N, (w p + w (up p i)) =
      (∑ p ∈ roots ι N with p i = 0, w p) +
      (∑ p ∈ roots ι N with p i + 1 = N, w (up p i)) := by
  rw [sum_add_distrib,
    ← sum_filter_add_sum_filter_not (roots ι N) (fun p => p i = 0) w,
    ← sum_filter_add_sum_filter_not (roots ι N) (fun p => p i + 1 = N) (fun p => w (up p i))]
  rw [inside_sum w N i,add_add_add_comm,twice,add_zero]

theorem total (c : Paint ι) {j : ι} {L : List ι} (all : ∀ i, i ∈ j :: L) (N : ℕ) :
    ∑ p ∈ roots ι N, weight c (j :: L) univ p =
      ∑ i : ι, ((∑ p ∈ roots ι N with p i = 0, weight c L (univ.erase i) p) +
        (∑ p ∈ roots ι N with p i + 1 = N, weight c L (univ.erase i) (up p i))) := by
  have good_all (p) : Good c (j :: L) univ p := by
    intro x _
    cases c x with
    | none => exact background _
    | some k => exact (foreground ..).mpr (all k)
  simp only [weight,if_pos (good_all _),bd]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => ends (weight c L (univ.erase i)) N i

assert_kernel_only total
end
end TetraStereo.Clar.Parity
