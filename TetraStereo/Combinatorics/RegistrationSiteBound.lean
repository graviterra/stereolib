import TetraStereo.Combinatorics.BinaryMarginalParity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Basic

/-! # A lower bound on the sites needed to hide a failed registration

The site permutations are unrestricted. Each coordinate can have its own
alphabet, which need not be finite. Missing a common permutation for all k
coordinates, but admitting one after every single omission, takes at least
2^(k-1) sites. The parity cube in `ParityRegistration` attains the bound.
-/

namespace TetraStereo.Combinatorics.RegistrationSiteBound

variable {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]

/-- Sites carrying one specified complete reading. -/
noncomputable def fibre {W : Type*} (a : X → W) (w : W) : Finset X := by
  classical exact Finset.univ.filter fun x => a x = w

private theorem mem_fibre {W : Type*} (a : X → W) (w : W) (x : X) :
    x ∈ fibre a w ↔ a x = w := by classical simp [fibre]

/-- A common permutation exists exactly when every complete reading occurs
equally often. This is valid for an arbitrary type of complete readings. -/
theorem perm_iff_fibre_counts {W : Type*} (a b : X → W) :
    (∃ e : Equiv.Perm X, ∀ x, a x = b (e x)) ↔
      ∀ w, (fibre a w).card = (fibre b w).card := by
  classical
  constructor
  · rintro ⟨e, he⟩ w
    exact Finset.card_equiv e (fun x => by rw [mem_fibre, mem_fibre, he x])
  · intro counts
    have f (w : W) : {x // a x = w} ≃ {x // b x = w} := by
      apply Fintype.equivOfCardEq
      simpa [Fintype.card_subtype, fibre] using counts w
    exact ⟨Equiv.ofFiberEquiv f, fun x => (Equiv.ofFiberEquiv_map f x).symm⟩

omit [Fintype ι] in
private theorem erase_eq_iff (t s : Finset ι) (i : ι) (hi : i ∉ s) :
    t.erase i = s ↔ t = s ∨ t = insert i s := by
  constructor
  · rintro rfl
    by_cases h : i ∈ t
    · exact Or.inr (Finset.insert_erase h).symm
    · exact Or.inl (Finset.erase_eq_of_notMem h).symm
  · rintro (rfl | rfl)
    · exact Finset.erase_eq_of_notMem hi
    · exact Finset.erase_insert hi

omit [Fintype ι] in
private theorem sum_fibre_edge (a : X → Finset ι) (s : Finset ι) (i : ι) (hi : i ∉ s) :
    (fibre a s).card + (fibre a (insert i s)).card =
      (fibre (fun x => (a x).erase i) s).card := by
  classical
  have dis : Disjoint (fibre a s) (fibre a (insert i s)) := by
    refine Finset.disjoint_left.mpr (fun x hs ht => ?_)
    have eq := ((mem_fibre a s x).mp hs).symm.trans ((mem_fibre a (insert i s) x).mp ht)
    exact hi (eq ▸ Finset.mem_insert_self i s)
  rw [← Finset.card_union_of_disjoint dis]
  congr 1
  ext x
  simp only [Finset.mem_union, mem_fibre, erase_eq_iff _ _ _ hi]

private noncomputable def mask {V : ι → Type*} (a w : ∀ j, V j) : Finset ι := by
  classical exact Finset.univ.filter fun j => a j = w j

omit [DecidableEq ι] in
private theorem mask_full {V : ι → Type*} (a w : ∀ j, V j) :
    mask a w = Finset.univ ↔ a = w := by
  classical
  constructor
  · intro h
    funext j
    have m : j ∈ mask a w := h ▸ Finset.mem_univ j
    simpa [mask] using m
  · rintro rfl
    simp [mask]

/-- Arbitrary alphabets and arbitrary site permutations. The lower bound
requires that *each* one-coordinate deletion admits a single joint match. -/
theorem minimal_failure_needs_sites {V : ι → Type*} (a b : X → (∀ j, V j))
    (i₀ : ι)
    (deleted : ∀ i, ∃ e : Equiv.Perm X, ∀ x j, j ≠ i → a x j = b (e x) j)
    (bad : ¬ ∃ e : Equiv.Perm X, ∀ x, a x = b (e x)) :
    2 ^ (Fintype.card ι - 1) ≤ Fintype.card X := by
  classical
  have unequal := mt (perm_iff_fibre_counts a b).mpr bad
  push_neg at unequal
  obtain ⟨w, hw⟩ := unequal
  let A (x : X) := mask (a x) w
  let B (x : X) := mask (b x) w
  have full (t : X → (∀ j, V j)) :
      fibre (fun x => mask (t x) w) Finset.univ = fibre t w := by
    ext x
    simp only [mem_fibre, mask_full]
  have different : (fun s => (fibre A s).card) ≠ fun s => (fibre B s).card := by
    intro h
    exact hw (by simpa only [A, B, full] using congrFun h Finset.univ)
  have marg : BinaryMarginalParity.SameDeletionMarginals
      (fun s => (fibre A s).card) (fun s => (fibre B s).card) := by
    intro s i hi
    rw [sum_fibre_edge A s i hi, sum_fibre_edge B s i hi]
    obtain ⟨e, he⟩ := deleted i
    apply Finset.card_equiv e
    intro x
    rw [mem_fibre, mem_fibre]
    have eq : (A x).erase i = (B (e x)).erase i := by
      ext j
      by_cases hj : j = i
      · simp [hj]
      · simp [A, B, mask, hj, he x j hj]
    rw [eq]
  have lower := (BinaryMarginalParity.both_masses_ge_half_cube marg different
    (Finset.univ.erase i₀) i₀ (Finset.notMem_erase _ _)).1
  have total : Fintype.card X = ∑ s ∈ (Finset.univ : Finset ι).powerset, (fibre A s).card := by
    have covers : ((Finset.univ : Finset X) : Set X).MapsTo A ((Finset.univ : Finset ι).powerset : Set (Finset ι)) :=
      fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)
    calc
      _ = ∑ s ∈ (Finset.univ : Finset ι).powerset,
            (Finset.univ.filter (fun x => A x = s)).card := by
        simpa only [Finset.card_univ] using Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ) (t := Finset.univ.powerset) (f := A) covers
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        congr 1
        ext x
        simp [mem_fibre]
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Finset.insert_erase (Finset.mem_univ _), ← total] at lower
  exact lower

assert_kernel_only TetraStereo.Combinatorics.RegistrationSiteBound.perm_iff_fibre_counts
assert_kernel_only TetraStereo.Combinatorics.RegistrationSiteBound.minimal_failure_needs_sites

end TetraStereo.Combinatorics.RegistrationSiteBound
