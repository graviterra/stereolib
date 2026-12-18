import TetraStereo.Combinatorics.UniversalMolClarPhysicalRows38

/-! # The 38-spin setting graph is complete multipartite

After Z, observing all outcomes with X at a prescribed pair
suffices exactly for pairs between different parts of sizes
13, 13, 5, 5, 2. The criterion also gives every informative
choice of two additional Z sites.
-/
namespace TetraStereo.Clar.Physical.Disk
open Finset Quantum Product Matching Patch38
open scoped Classical ComplexConjugate
noncomputable section

variable {i j a b : Site}

def classSize (k : Fin 5) := (univ.filter fun i => part i = k).card

theorem sizes : ∀ k, classSize k = ![13,13,5,5,2] k := by decide +kernel

def first : Fin 5 → Site := ![.inr 0,.inr 2,.inr 4,.inr 7,.inr 8]
def second : Fin 5 → Site := ![.inr 1,.inr 6,.inr 9,.inr 12,.inl 10]

theorem reps : ∀ k, part (first k) = k ∧ part (second k) = k ∧ first k ≠ second k :=
  by decide +kernel

theorem spare (h : part i ≠ part j) (k : Fin 5) :
    ∃ a, outside i j a ∧ part a = k := by
  obtain ⟨p,q,n⟩ := reps k
  by_cases u : outside i j (first k)
  · exact ⟨_,u,p⟩
  refine ⟨second k,?_,q⟩
  unfold outside at *
  grind

def profile (i j t : Fin 5) : Bool := flag i t ^^ flag j t

theorem separate : ∀ c d, c ≠ d → ∃ t u, profile c d t ≠ profile c d u := by decide +kernel

theorem at_site (g : outside i j a) :
    moves (solution leftSheets i j) (solution rightSheets i j) a =
      profile (part i) (part j) (part a) := by
  rw [sheet_change,lookup _ _ g.1.symm,lookup _ _ g.2.symm]
  rfl

theorem detects (h : i ≠ j) :
    variation ψ38 φ38 (xmask i j) ≠ 0 ↔ part i ≠ part j := by
  change variation (ray p q r s) (ray r s p q) _ ≠ 0 ↔ _
  rw [spanning_setting pair38 pq h (solution_twist leftSheets h) (solution_twist rightSheets h)]
  constructor
  · rintro ⟨a,b,u,v,m⟩ e
    rw [at_site u,at_site v,e,profile,profile] at m
    simp at m
  · intro e
    obtain ⟨t,u,k⟩ := separate _ _ e
    obtain ⟨a,f,c⟩ := spare e t
    obtain ⟨b,g,d⟩ := spare e u
    exact ⟨a,b,f,g,by rw [at_site f,at_site g,c,d];exact k⟩

theorem distance (h : i ≠ j) :
    variation ψ38 φ38 (xmask i j) = if part i = part j then 0 else 1/2^18 := by
  split
  next k => exact by_contra fun n => (detects h).mp n k
  next k => exact (pair38.variation_eq (xmask_cost h) ((detects h).mpr k)).trans overlap38

def Works (i j : Site) :=
  Supplement G.edge (fun z => effect (setting (xmask i j) z))

theorem works (h : i ≠ j) : Works i j ↔ part i ≠ part j := by
  rw [←detects h,Works,standard loss (fun z => refines_joint _ _),ne_eq,variation_zero]
  exact not_forall.symm

def splits (i j a b : Site) :=
  profile (part i) (part j) (part a) ≠ profile (part i) (part j) (part b)

theorem pulse_gap (h : i ≠ j) (u : outside i j a) (v : outside i j b) (d : a ≠ b) :
    ‖contrast ψ38 φ38 (matrix (pulse i j a b))‖ =
      if splits i j a b then 1/2^17 else 0 := by
  have e := spanning_pulse pair38 pq u v d (solution_twist leftSheets h) (solution_twist rightSheets h)
  rw [at_site u,at_site v,overlap38] at e
  exact e.trans (by
    by_cases l : profile (part i) (part j) (part a) = profile (part i) (part j) (part b) <;>
      norm_num [splits,l])

theorem event_gap (h : i ≠ j) (u : outside i j a) (v : outside i j b) (d : a ≠ b) (z : Bits Idx) :
    ‖contrast ψ38 φ38 (marginal (quartet i j a b) (xmask i j) z)‖ =
      if splits i j a b then 1/2^21 else 0 := by
  rw [four_norm normalized38.1 normalized38.2.1 normalized38.2.2.2.2.1 (quartet_size h u v d),
    quartet_word,pulse_gap h u v d]
  split <;> norm_num

theorem event_iff (h : i ≠ j) (u : outside i j a) (v : outside i j b) (d : a ≠ b) (z : Bits Idx) :
    Supplement G.edge (fun _ : Unit => marginal (quartet i j a b) (xmask i j) z) ↔ splits i j a b := by
  rw [repair_iff loss (fun _ => refines_marginal _ _ _)]
  change (∃ _ : Unit, contrast ψ38 φ38 _ ≠ 0) ↔ _
  simp only [exists_const]
  rw [←norm_ne_zero_iff,event_gap h u v d]
  split <;> simp_all

assert_kernel_only sizes
assert_kernel_only detects
assert_kernel_only distance
assert_kernel_only works
assert_kernel_only pulse_gap
assert_kernel_only event_gap
assert_kernel_only event_iff
end
end TetraStereo.Clar.Physical.Disk
