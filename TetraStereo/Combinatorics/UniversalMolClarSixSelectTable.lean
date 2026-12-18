import TetraStereo.Combinatorics.UniversalMolClarSixSelectBalanced

/-! # Selecting a basis from the common Z table
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Quantum Inertia Six.Selection
open scoped Classical ComplexConjugate
noncomputable section

open Support

def data (f : State → ℂ) := fun s => Complex.normSq (f s)

theorem data_iff {f g : State → ℂ} : data f = data g ↔ SameZ (vector f) (vector g) :=
  funext_iff.trans labelled_z.symm

def consistentWith (μ : State → ℝ) (D : Obs State) :=
  ∃ g : State → ℂ, TotalSinglet (vector g) ∧ data g = μ ∧ D = gram (vector g)

theorem consistentWith_iff {f : State → ℂ} {D : Obs State} :
    consistentWith (data f) D ↔ D ∈ rays f := by
  constructor
  · rintro ⟨g,h,z,e⟩
    exact ⟨g,h,data_iff.mp z.symm,e⟩
  rintro ⟨g,h,z,e⟩
  exact ⟨g,h,(data_iff.mpr z).symm,e⟩

def realData (D E : Obs State) :=
  ∀ M : Sites Idx → Obs Bool, (∀ i, Quantum.Sym (M i)) → pair D (tens M) = pair E (tens M)

def reads (μ : State → ℝ) (w : Detector) :=
  ∀ D E, consistentWith μ D → consistentWith μ E →
    output w (first Idx) D = output w (first Idx) E → realData D E

def identifies (μ : State → ℝ) (w : Detector) (Z : Set State) :=
  ∀ D E, consistentWith μ D → consistentWith μ E →
    (∀ a ∈ Z, output w a D = output w a E) → D = E

theorem finite_table {μ : State → ℝ} (h : {D | consistentWith μ D}.Finite) :
    (∃ t : Knobs, reads μ (ratios false t)) ∧
    (∃ t : Knobs, identifies μ (ratios true t) {first Idx}) := by
  obtain ⟨t,f⟩ := Six.Selection.finite false h.toFinset
  obtain ⟨s,g⟩ := Six.Selection.finite true h.toFinset
  refine ⟨⟨t,?_⟩,⟨s,?_⟩⟩
  · intro D E d e o M m
    exact (f D (h.mem_toFinset.mpr d) E (h.mem_toFinset.mpr e) o).lift M
      (fun i => symmetric _ (m i))
  intro D E d e o
  exact (g D (h.mem_toFinset.mpr d) E (h.mem_toFinset.mpr e) (o _ (Set.mem_singleton _))).all

def pairLabels : Set State := {first Idx,second pivot}

theorem disk_table (x y : ℂ) :
    (∃ t : Knobs, reads (data (state x y)) (ratios false t)) ∧
    (∃ t : Knobs, identifies (data (state x y)) (wing pivot t) pairLabels) := by
  obtain ⟨t,f⟩ := real_disk
  obtain ⟨s,g⟩ := two_disk
  refine ⟨⟨t,?_⟩,⟨s,?_⟩⟩
  · intro D E d e o
    obtain ⟨u,h,z,rfl⟩ := consistentWith_iff.mp d
    obtain ⟨v,k,w,rfl⟩ := consistentWith_iff.mp e
    obtain ⟨a,_,p⟩ := subset_disk h z
    obtain ⟨b,_,q⟩ := subset_disk k w
    rw [p,q] at o
    exact (disk_products p q).mpr (f _ _ _ _ o)
  intro D E d e o
  rw [consistentWith_iff,exceptional_rays] at d e
  obtain ⟨a,_,rfl⟩ := d
  obtain ⟨b,_,rfl⟩ := e
  rw [g _ _ _ _ (o _ (by simp [pairLabels])) (o _ (by simp [pairLabels]))]

assert_kernel_only finite_table
assert_kernel_only disk_table
end
end TetraStereo.Clar.Patch50.Rigidity
