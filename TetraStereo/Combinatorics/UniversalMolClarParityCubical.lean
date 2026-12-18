import TetraStereo.Combinatorics.UniversalMolClarParityMirror

/-! # Cubical parity with one folded face

On an even grid the reflection of a nonempty set of tangential
axes fixes no facet of the folded side. All other outer sides
have zero weight by hypothesis. A single canonical crossing in
the interior would therefore give a contradiction modulo two.
-/
namespace TetraStereo.Clar.Parity
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {n : ℕ} {p : Node ι} {R : Finset ι} {i h j : ι}
  {c : Paint ι} {L : List ι}

def Folded (c : Paint ι) (N : ℕ) (h : ι) (R : Finset ι) :=
  ∀ x, (∀ k, x k ≤ N) → x h = 0 → c (rev R N x) = c x

theorem folded_sum (t : h ∉ R) (rich : R.Nonempty) (fold : Folded c (2*n) h R)
    (L : List ι) :
    ∑ p ∈ roots ι (2*n) with p h = 0, weight c L (univ.erase h) p = 0 := by
  let S := (univ : Finset ι).erase h
  let W := (roots ι (2*n)).filter fun p => p h = 0
  have inside (p) (k : p ∈ W) : InGrid (2*n) S p :=
    (grid (mem_filter.mp k).1).low h
  apply sum_involution (fun p _ => mirror R (2*n) S p)
  · intro p k
    have a (x) (v : Vertex S p x) : c (rev R (2*n) x) = c x :=
      fold _ ((inside p k).vertex v) (v.same.trans (mem_filter.mp k).2)
    exact (congrArg (_ + ·) (weight_mirror (inside _ k) a L)).trans (twice _)
  · intro p k _ eq
    obtain ⟨r,m⟩ := rich
    have ne : r ≠ h := fun g => t (g ▸ m)
    have b := in_roots.mp (mem_filter.mp k).1 r
    have u := congrFun eq r
    simp [mirror,S,ne,m] at u
    omega
  · intro p k
    obtain ⟨m,x⟩ := mem_filter.mp k
    refine mem_filter.mpr ⟨in_roots.mpr ?_,by simp [mirror,t,x]⟩
    intro r
    have b := in_roots.mp m r
    by_cases u : r ∈ R
    · have ne : r ≠ h := fun g => t (g ▸ u)
      simp [mirror,S,ne,u];omega
    simpa [mirror,u] using b
  intro p k
  exact mirror_mirror _ (inside _ k)

theorem parity (all : ∀ i, i ∈ j :: L)
    (t : h ∉ R) (rich : R.Nonempty) (fold : Folded c (2*n) h R)
    (lo : ∀ i, i ≠ h → ∀ p ∈ roots ι (2*n), p i = 0 → weight c L (univ.erase i) p = 0)
    (hi : ∀ i, ∀ p ∈ roots ι (2*n), p i + 1 = 2*n → weight c L (univ.erase i) (up p i) = 0) :
    ∑ p ∈ roots ι (2*n), weight c (j :: L) univ p = 0 := by
  rw [total c all]
  apply sum_eq_zero
  intro i _
  rw [sum_eq_zero (s := (roots ι (2*n)).filter fun p => p i + 1 = 2*n)
      (fun p m => hi i p (mem_filter.mp m).1 (mem_filter.mp m).2),add_zero]
  by_cases k : i = h
  · subst i;exact folded_sum t rich fold L
  exact sum_eq_zero fun p m => lo i k p (mem_filter.mp m).1 (mem_filter.mp m).2

theorem cubical (d : (j :: L).Nodup) (all : ∀ i, i ∈ j :: L)
    (t : h ∉ R) (rich : R.Nonempty) (fold : Folded c (2*n) h R)
    (lo : ∀ i, i ≠ h → ∀ p ∈ roots ι (2*n), p i = 0 → weight c L (univ.erase i) p = 0)
    (hi : ∀ i, ∀ p ∈ roots ι (2*n), p i + 1 = 2*n → weight c L (univ.erase i) (up p i) = 0)
    (m : p ∈ roots ι (2*n))
    (cross : ∀ x, Vertex univ p x → c x = pick (j :: L) (fun i => p i < x i))
    (only : ∀ q ∈ roots ι (2*n), weight c (j :: L) univ q ≠ 0 → q = p) : False := by
  have s := parity all t rich fold lo hi
  rw [sum_eq_single_of_mem p m (fun q h ne => by_contra fun u => ne (only _ h u))] at s
  have eq : (j :: L).toFinset = univ := by
    ext i;exact iff_of_true (List.mem_toFinset.mpr (all i)) (mem_univ i)
  have c1 := canonical (c := c) (p := p) d (by rw [eq];exact cross)
  rw [eq,s] at c1
  exact zero_ne_one c1

assert_kernel_only cubical
end
end TetraStereo.Clar.Parity
