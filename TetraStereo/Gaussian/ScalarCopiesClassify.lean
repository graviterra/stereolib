import TetraStereo.Gaussian.ScalarCopiesDetect

/-!
# Graviterra — support classifies vector orbits, weights classify scores

For the shared cuts one can recover the three labels that occur by
vector equations. The normalized ranks of just two kernels also give
all their weights.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable

variable (n : ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  [Module ℚ (V (Copies n) u hu)] {s t r w : Finset (Copies n)}
local notation "W" => V (Copies n) u hu
local notation "D" => shared n u hu
local notation "T" => ranked (model (Copies n) u hu)
local notation "B" => broadcast u hu
local notation "X₀" => tripleAction u hu s t
local notation "Y₀" => tripleAction u hu r w

theorem witnessed (dis : Disjoint s t) (i : Copies n) : ∃ x, test (colour s t i) X₀ x := by
  obtain ⟨x,hx⟩ := nonzero_broadcast n u hu
  let y := mask u hu {i} x
  have hi : B i y = x := (at_mask u hu x (Finset.mem_singleton_self _)).trans (hx i).1
  have e : X₀ y = letter n u hu (colour s t i) y := by
    have a (b) (j) : B j (letter n u hu b y) = letter n u hu b (B j y) := by
      rcases b with _|(_|_)
      · exact (uniform_shear u hu _ _).symm
      · rfl
      exact map_add (B j) _ _
    apply ext_broadcast u hu
    intro j
    rw [triple_component n u hu dis,a]
    by_cases h : j = i
    · subst j; rfl
    have eq : B j y = 0 := off_mask u hu x (by simpa using h)
    have z (b) : letter n u hu b 0 = 0 := by
      rcases b with _|(_|_) <;> simp [letter,twice_apply]
    rw [eq,z,z]
  have nz : y ≠ 0 := fun h => (hx i).2 (by rw [← hi,h,AddMonoidHom.map_zero])
  refine ⟨y,?_⟩
  cases b : colour s t i with
  | some k =>
    rw [b] at e
    cases k <;> exact ⟨nz,e⟩
  | none =>
    intro z
    have bad := congrArg (B i) z
    rw [triple_component n u hu dis,map_add,map_sub,triple_component n u hu dis,hi,b] at bad
    exact (detect n u hu none none x).mpr ⟨rfl,(hx i).2⟩ bad

theorem in_support (dis : Disjoint s t) (b) :
    b ∈ Set.range (colour s t) ↔ ∃ x, test b X₀ x := by
  constructor
  · rintro ⟨i,rfl⟩
    exact witnessed n u hu dis i
  rintro ⟨x,h⟩
  obtain ⟨i,hi⟩ := projects_test n u hu dis h
  exact ⟨i,((detect n u hu _ _ _).mp hi).1.symm⟩

theorem similar_iff (dis : Disjoint s t) (dis' : Disjoint r w) :
    Similar X₀ Y₀ ↔ Set.range (colour s t) = Set.range (colour r w) := by
  refine ⟨?_,triple_similar n u hu dis dis'⟩
  rintro ⟨g,h,_⟩
  have back (x) : g.symm (Y₀ x) = X₀ (g.symm x) :=
    g.injective (by rw [g.apply_symm_apply,h,g.apply_symm_apply])
  ext b
  rw [in_support n u hu dis,in_support n u hu dis']
  exact ⟨fun ⟨x,hx⟩ => ⟨_,test_map g h hx⟩,fun ⟨y,hy⟩ => ⟨_,test_map g.symm back hy⟩⟩

theorem classify (dis : Disjoint s t) (dis' : Disjoint r w) :
    (Similar X₀ Y₀ ↔ Set.range (colour s t) = Set.range (colour r w)) ∧
    (Agrees T D X₀ Y₀ ↔ fraction s = fraction r ∧ fraction t = fraction w) :=
  ⟨similar_iff n u hu dis dis',score_iff n u hu dis dis'⟩

#print axioms witnessed
#print axioms in_support
#print axioms similar_iff
#print axioms classify

end Graviterra.Gaussian.Cycle
end
