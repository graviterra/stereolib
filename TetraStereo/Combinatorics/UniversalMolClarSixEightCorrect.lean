import TetraStereo.Combinatorics.UniversalMolClarSixEightClosed

/-! # Every four-point sublist gives the required lower-degree separators
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {S : Finset ℂ} {Z : Five}

def choices (k : ℕ) : Finset (Finset (Fin 5)) := univ.powersetCard (k+1)

def Correct (Z : Five) :=
  ∀ k : Fin 3, ∀ s : choices (k.val+1), ¬Incident (k.val+1) s.val Z

theorem correct_open : IsOpen {Z | Correct Z} := by
  unfold Correct
  rw [Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro k
  rw [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun s => (incident_closed _ _).isOpen_compl

theorem Correct.test (c : Correct Z) {k : ℕ} (u : 1 ≤ k) (b : k ≤ 3)
    (s : Finset (Fin 5)) (p : s.card = k+1) : ¬Incident k s Z := by
  obtain _|k := k
  · omega
  exact c ⟨k,by omega⟩ ⟨s,mem_powersetCard.mpr ⟨subset_univ _,p⟩⟩

theorem Correct.flexible (c : Correct Z) (p : S ⊆ univ.image Z)
    (q : S.card = 4) (a : Above S) : Flexible 3 S := by
  intro k T b h P Q l m t v f e
  have w := card_le_card b
  have d : k ≤ 3 := by omega
  obtain ⟨U,V,y,r⟩ := boxed f l m t v e
  let I := univ.filter fun i => Z i ∈ T
  have g : T ⊆ I.image Z := by
    intro z j
    obtain ⟨i,u,rfl⟩ := mem_image.mp (p (b j))
    exact mem_image_of_mem _ (mem_filter.mpr ⟨u,j⟩)
  have j := (card_le_card g).trans card_image_le
  obtain ⟨s,u,o⟩ := exists_subset_card_eq (s := I) (n := k+1) (by omega)
  refine c.test (f.positive l m) d s o ⟨(U,V),fun i => ?_,r⟩
  have x := (mem_filter.mp (u i.property)).2
  exact test_zero ((body_degree U).trans d) ((body_degree V).trans d)
    (body_real _) (body_real _) (a _ (b x)) (y _ x)

assert_kernel_only Correct.flexible
assert_kernel_only correct_open
end
end TetraStereo.Clar.Six.Eight
