import TetraStereo.Combinatorics.UniversalSpinPositiveDecision
import TetraStereo.Combinatorics.UniversalSpinSquareWords

/-!
# The spin dimension including exact absence

Use the same positive filter a second time, now at zero for a negative
sum of squares. Its kernel is the intersection of the two level spaces.
An empty intersection of nonzero states gets the answer zero.
-/
namespace TetraStereo.Combinatorics.SpinReturn.Positive
open Module Module.End LinearMap Equiv Binary Universal Lattice.Network

section
variable {α : Type} [DecidableEq α]

def nullityF (d : ℕ) (m : ℕ → Expr α) (z : Expr α) : Formula α :=
  .or (readTest d m m z) (.and (.not (test d m)) (.eq z 0))

theorem nullity_iff {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) (h : T.IsSymmetric)
    (hn : ∀ u : ℂ, T.HasEigenvalue u → u.re ≤ 0)
    {d : ℕ} (hd : finrank ℂ V = d) (m : ℕ → Expr α) (z : Expr α) (ρ : α → ℝ)
    (hm : ∀ i, ((m i).eval ρ : ℂ) = moments T i) :
    (nullityF d m z).Holds ρ ↔ z.eval ρ = (finrank ℂ (eigenspace T 0) : ℝ) := by
  have unit : ∀ i, ((m i).eval ρ : ℂ) = trace ℂ V (1 * T ^ i) := by
    intro i
    rw [hm,one_mul]
    rfl
  have tr : reading T 0 1 = (finrank ℂ (eigenspace T 0) : ℂ) := by
    rw [reading_restrict _ _ h _ (Commute.one_right T)]
    exact trace_one _ _
  have eq : (∃ p, Selects T p) ↔ T.HasEigenvalue 0 :=
    ⟨fun ⟨_,hp⟩ => (top_of_selects _ h hp).1, fun hz => selects_of_top T h hz hn⟩
  rw [nullityF, Formula.Holds, read_iff T h hd m m z ρ hm 1 unit, tr, Formula.Holds,
    Formula.Holds, Formula.Holds, test_iff, ground_test T _ hm hd]
  by_cases hz : T.HasEigenvalue 0
  · simp only [eq,hz,true_and,not_true,false_and,or_false]
    rw [← Complex.ofReal_natCast, Complex.ofReal_inj]
  · have he : eigenspace T 0 = ⊥ := not_ne_iff.mp hz
    have dim : finrank ℂ (eigenspace T 0) = 0 := Submodule.finrank_eq_zero.mpr he
    rw [dim]
    simp [eq,hz]
end

variable {α I : Type} [Fintype I] [LinearOrder I] [DecidableEq α]
  (J : I → I → Expr α) (E s z : Expr α)

/-- A dimension at any proposed energy and spin-square value. -/
def jointF : Formula α :=
  nullityF (2 ^ Fintype.card I) (fun k => jointWord J E s k 1) z

theorem joint_iff (ρ : α → ℝ) :
    (jointF J E s z).Holds ρ ↔ z.eval ρ =
      (finrank ℂ (eigenspace (H (weights J ρ)) (E.eval ρ : ℂ) ⊓
         eigenspace (HalfSpin.casimir (basis I)) (s.eval ρ : ℂ) :
          Submodule ℂ (Space I)) : ℝ) := by
  let A := shift (H (weights J ρ)) (E.eval ρ)
  let B := shift (HalfSpin.casimir (basis I)) (s.eval ρ)
  have ha : A.IsSymmetric := shift_symm _ _ (symmetric _)
  have hb : B.IsSymmetric := shift_symm _ _
    (HalfSpin.casimir_hermitian (basis I) (action I) (act I) (unitary I))
  have hm (i : ℕ) : ((jointWord J E s i 1).eval ρ : ℂ) = moments (reject A B) i := by
    rw [jointWord_eval,map_one,one_mul]
    rfl
  rw [jointF, nullity_iff _ (reject_symm A B ha hb) (reject_le A B ha hb)
    (Lattice.size_eq (basis I)) _ _ _ hm, reject_space A B ha hb]
  have ea : eigenspace A 0 = eigenspace (H (weights J ρ)) (E.eval ρ : ℂ) :=
    shift_space _ _
  have eb : eigenspace B 0 = eigenspace (HalfSpin.casimir (basis I)) (s.eval ρ : ℂ) :=
    shift_space _ _
  rw [ea,eb]

assert_kernel_only nullity_iff
assert_kernel_only joint_iff

end TetraStereo.Combinatorics.SpinReturn.Positive
