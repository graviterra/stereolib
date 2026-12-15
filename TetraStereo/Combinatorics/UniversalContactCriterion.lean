import TetraStereo.Combinatorics.UniversalContactScale

/-!
# Which couplings permit one tuple for every feasible pattern?

On a compact domain with coordinates below four, closure under
pointwise maxima is necessary and sufficient for the following uniform
property. Under arbitrary coordinate caps and any family of interval
contacts, every individually attainable word of contact parities can
be read at a common tuple. A scaled two-tip probe detects any missing
binary maximum. This is a parameter-level test, with real bounds.
It does not assume that several frames can be glued in physical space.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Coupled
open Set

variable {I : Type} {D : Set (I → ℝ)}

def Uniform (D : Set (I → ℝ)) :=
  ∀ (w : I → ℝ) (E : Type) (key : E → I) (C : E → Band),
    (∃ x b, Works D w key C x b) →
    ∃ z, ∀ b, (∃ x, Works D w key C x b) → Works D w key C z b

theorem uniform_of_max (c : IsCompact D) (j : MaxClosed D) : Uniform D := by
  rintro w E key C ⟨x,b,hx,cap,ok⟩
  have localHit : (Local D w key C).Nonempty := ⟨x,hx,cap,fun e => ⟨b e,ok e⟩⟩
  obtain ⟨z,_,all⟩ := simultaneous D w key C c j localHit
  exact ⟨z,fun a => (all a).mp⟩

theorem probes_imply_max (bound : ∀ x ∈ D, ∀ i, x i < 4)
    (u : ∀ (w : I → ℝ) (C : I → Band), (∃ x b, Works D w id C x b) →
       ∃ z, ∀ b, (∃ x, Works D w id C x b) → Works D w id C z b) : MaxClosed D := by
  classical
  intro x hx y hy
  let w := x ⊔ y
  have cap : ∀ i, w i < 4 := fun i => max_lt (bound x hx i) (bound y hy i)
  let C := fun i => detector (w i) (cap i)
  let word (v : I → ℝ) (i : I) := decide (v i ≠ w i)
  have works (v) (hv : v ∈ D) (le : v ≤ w) : Works D w id C v (word v) := by
    refine ⟨hv,le,fun i => (detector_fits (le i) (cap i) _).mpr ?_⟩
    by_cases eq : v i = w i
    · exact .inr eq
    exact .inl (decide_eq_true eq)
  have a := works x hx le_sup_left
  have b := works y hy le_sup_right
  obtain ⟨z,hz⟩ := u w C ⟨x,_,a⟩
  have lock (v) (h : Works D w id C v (word v)) (i) (eq : v i = w i) :
      z i = w i := by
    obtain ⟨_,le,fit⟩ := hz _ ⟨v,h⟩
    exact ((detector_fits (le i) (cap i) (word v i)).mp (fit i)).resolve_left
      (fun pass => of_decide_eq_true pass eq)
  have eq : z = w := by
    funext i
    rcases le_total (x i) (y i) with le|ge
    · exact lock y b i (max_eq_right le).symm
    exact lock x a i (max_eq_left ge).symm
  change w ∈ D
  rw [← eq]
  exact (hz _ ⟨x,a⟩).1

theorem max_of_uniform (bound : ∀ x ∈ D, ∀ i, x i < 4) (u : Uniform D) :
    MaxClosed D := probes_imply_max bound fun w C => u w I id C

theorem criterion (c : IsCompact D) (bound : ∀ x ∈ D, ∀ i, x i < 4) :
    Uniform D ↔ MaxClosed D := ⟨max_of_uniform bound,uniform_of_max c⟩

assert_kernel_only uniform_of_max
assert_kernel_only probes_imply_max
assert_kernel_only max_of_uniform
assert_kernel_only criterion
end TetraStereo.Combinatorics.Universal.Flip.Fan.Coupled
