import TetraStereo.Combinatorics.UniversalMolClarSixDoubleIncidence

/-! # Two alternatives for the post-deletion test
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {J : Type*} {n : ℕ} {l h a : Bool} {S T : Finset ℂ}

/-- The auxiliary construction keeps both tangents in the original degree.
The last step instead lowers the degree by the number of deletions. -/
def Check (n : ℕ) (aux l h : Bool) (S : Finset ℂ) :=
  if aux then Rule n l h S else RealSection (n-l.toNat-h.toNat) S

structure Level (n : ℕ) (aux : Bool) (S : Finset ℂ) : Prop where
  above : Above S
  atList : ∀ T ⊆ S, ∀ l h : Bool, S.card ≤ T.card+l.toNat+h.toNat → Check n aux l h T

theorem Level.rule (p : Level n true S) (u : T ⊆ S)
    (e : S.card ≤ T.card+l.toNat+h.toNat) : Rule n l h T := p.atList T u l h e

theorem Level.top (p : Level n a S) : RealSection n S := by
  have b := p.atList S (Subset.refl _) false false le_rfl
  cases a
  · exact b
  exact ordinary.mp b

theorem Check.up (p : Check n a l h S) (u : S ⊆ T) : Check n a l h T := by
  cases a
  · exact fun P Q b c d e f s => p P Q b c d e f fun _ m => s _ (u m)
  exact fun P Q b c d e f y z s => p P Q b c d e f y z fun _ m => s _ (u m)

theorem check_open (n : ℕ) (a l h : Bool) (s : Finset J) :
    IsOpen {Z : J → ℂ | Check n a l h (s.image Z)} := by
  cases a
  · exact section_open _ _
  exact rule_open _ _ _ _

theorem extra_open (n : ℕ) (a l h : Bool) (S : Finset ℂ) :
    IsOpen {z | Check n a l h (insert z S)} := by
  let W := more (fun i : S => i.val)
  have o : Continuous W := by
    apply continuous_pi
    rintro (_|i)
    · exact continuous_id
    exact continuous_const
  have g (z : ℂ) : univ.image (W z) = insert z S := by
    ext w
    constructor
    · intro t
      obtain ⟨(_|i),_,rfl⟩ := mem_image.mp t
      · exact mem_insert_self _ _
      exact mem_insert_of_mem i.property
    intro t
    rcases mem_insert.mp t with rfl|t
    · exact mem_image.mpr ⟨none,mem_univ _,rfl⟩
    exact mem_image.mpr ⟨some ⟨w,t⟩,mem_univ _,rfl⟩
  have e : {z | Check n a l h (insert z S)} =
      W ⁻¹' {Z | Check n a l h (univ.image Z)} := by
    ext z
    simp [g]
  rw [e]
  exact (check_open _ _ _ _ univ).preimage o

assert_kernel_only Level.top
assert_kernel_only extra_open
end
end TetraStereo.Clar.Six.Double
