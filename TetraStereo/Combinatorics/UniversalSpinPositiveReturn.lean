import TetraStereo.Combinatorics.UniversalSpinPositiveMinimum

/-!
# An executable formula for a concealed return, from exchange expressions alone

The endpoint dimensions and the separating character value are bound
internally. The input group list must cover the finite group. All three
ordered tables are checked against the action, including the middle one.
-/
namespace TetraStereo.Combinatorics.SpinReturn.Positive
open Module Module.End LinearMap Equiv Binary Universal Lattice.Network

variable {α I : Type} [Fintype I] [LinearOrder I] [DecidableEq α]
    (J K L : I → I → Expr α) (s : Expr α) (g : Perm I)

def pureF : Formula α :=
  hide (.and (atCharacter (extend J) 1 slot)
    (atJoint (extend J) (s.rename Sum.inr) slot))

def separatesF : Formula α :=
  hide (.and (atCharacter (extend J) g slot)
    (.not (atCharacter (extend L) g slot)))

noncomputable def groundSpace (D : Coupling I) :=
  eigenspace (H D) (energy D)

theorem dimension_iff (z : Expr α) (ρ : α → ℝ) :
    (atCharacter J 1 z).Holds ρ ↔
      z.eval ρ = (finrank ℂ (groundSpace (weights J ρ)) : ℝ) := by
  rw [atCharacter_iff, map_one, reading_restrict _ _ (symmetric _) _ (Commute.one_right _)]
  have tr : trace ℂ (eigenspace (H (weights J ρ)) (energy (weights J ρ)))
      ((1 : Module.End ℂ (Space I)).restrict (preserves _ _ _ (Commute.one_right _))) =
      (finrank ℂ (groundSpace (weights J ρ)) : ℂ) := trace_one _ _
  rw [tr, ← Complex.ofReal_natCast, Complex.ofReal_inj]
  simp

noncomputable def target (I : Type) [Fintype I] [LinearOrder I] (r : ℝ) :=
  eigenspace (HalfSpin.casimir (basis I)) (r : ℂ)

private theorem rank_iff (S W : Submodule ℂ (Space I)) :
    (∃ a : Fin 1 → ℝ, a 0 = (finrank ℂ S : ℝ) ∧
      a 0 = (finrank ℂ (S ⊓ W : Submodule ℂ (Space I)) : ℝ)) ↔ S ≤ W := by
  constructor
  · rintro ⟨_,e,f⟩
    exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left
      (Nat.cast_injective (R := ℝ) (f.symm.trans e)))
  · intro le
    rw [inf_eq_left.mpr le]
    exact ⟨fun _ => _, rfl, rfl⟩

theorem pureF_iff (ρ : α → ℝ) :
    (pureF J s).Holds ρ ↔ groundSpace (weights J ρ) ≤ target I (s.eval ρ) := by
  rw [pureF, hide_iff, ← rank_iff]
  apply exists_congr
  intro a
  rw [Formula.Holds, dimension_iff, atJoint_iff, weights_extend, Expr.eval_rename]
  rfl

theorem absentF_iff (ρ : α → ℝ) :
    (atJoint J s 0).Holds ρ ↔ Disjoint (groundSpace (weights J ρ)) (target I (s.eval ρ)) := by
  rw [atJoint_iff, eq_comm, show (0 : Expr α).eval ρ = 0 by simp, Nat.cast_eq_zero,
    Submodule.finrank_eq_zero, disjoint_iff]
  rfl

theorem separatesF_iff (ρ : α → ℝ)
    (hj : ∀ i j, weights J ρ (g i) (g j) = weights J ρ i j)
    (hl : ∀ i j, weights L ρ (g i) (g j) = weights L ρ i j) :
    (separatesF J L g).Holds ρ ↔
      reading (H (weights J ρ)) (energy (weights J ρ)) (action I g) ≠
      reading (H (weights L ρ)) (energy (weights L ρ)) (action I g) := by
  simp only [separatesF, hide_iff, Formula.Holds, atCharacter_iff, weights_extend,
    hj, hl, implies_true, true_and, slot, Expr.eval, Sum.elim_inl]
  constructor
  · rintro ⟨a,h,k⟩ eq
    exact k (h.trans eq)
  · intro ne
    obtain ⟨r,e⟩ := real_character J g ρ hj
    exact ⟨fun _ => r,e,fun eq => ne (e.symm.trans eq)⟩

assert_kernel_only dimension_iff
assert_kernel_only pureF_iff
assert_kernel_only absentF_iff
assert_kernel_only separatesF_iff

variable {G : Type} [Group G] (site : G →* Perm I) (gs : List G)

def covariantF : Formula α :=
  .all gs fun h => invariantF J (site h)

/-- Only exchange laws, a spin-square label and the site action are inputs. -/
def concealedF : Formula α :=
  .and (covariantF J site gs) <|
  .and (covariantF K site gs) <|
  .and (covariantF L site gs) <|
  .and (pureF J s) <|
  .and (atJoint K s 0) <|
  .and (pureF L s) <|
    .any gs fun h => separatesF J L (site h)

omit [DecidableEq α] in
theorem covariantF_iff (cover : ∀ h, h ∈ gs) (ρ : α → ℝ) :
    (covariantF J site gs).Holds ρ ↔ SymmetricWeights site (weights J ρ) := by
  simp [covariantF, invariantF, cover, SymmetricWeights, weights]

theorem concealedF_iff [Fintype G] (cover : ∀ h, h ∈ gs) (ρ : α → ℝ) :
    (concealedF J K L s site gs).Holds ρ ↔
      ∃ (hj : SymmetricWeights site (weights J ρ)) (hk : SymmetricWeights site (weights K ρ))
        (hl : SymmetricWeights site (weights L ρ)),
        Concealed (system site _ hj) (system site _ hk) (system site _ hl) (s.eval ρ : ℂ) := by
  simp only [concealedF, Formula.Holds, covariantF_iff _ _ _ cover, pureF_iff, absentF_iff,
    Formula.holds_any, cover, true_and]
  have eq (hj : SymmetricWeights site (weights J ρ)) (hk : SymmetricWeights site (weights K ρ))
      (hl : SymmetricWeights site (weights L ρ)) :
      Concealed (system site _ hj) (system site _ hk) (system site _ hl) (s.eval ρ : ℂ) ↔
        groundSpace (weights J ρ) ≤ target I (s.eval ρ) ∧
        Disjoint (groundSpace (weights K ρ)) (target I (s.eval ρ)) ∧
        groundSpace (weights L ρ) ≤ target I (s.eval ρ) ∧
        ∃ h, (separatesF J L (site h)).Holds ρ := by
    rw [Concealed, Returns, level_iff _ _ _ _ _ _ _
      (system site _ hj).hermitian (system site _ hl).hermitian,
      not_forall, and_assoc, and_assoc]
    simp only [fun h => separatesF_iff J L (site h) ρ (hj h) (hl h)]
    rfl
  constructor
  · rintro ⟨hj,hk,hl,h⟩
    exact ⟨hj,hk,hl,(eq hj hk hl).mpr h⟩
  · rintro ⟨hj,hk,hl,h⟩
    exact ⟨hj,hk,hl,(eq hj hk hl).mp h⟩

assert_kernel_only covariantF_iff
assert_kernel_only concealedF_iff

end TetraStereo.Combinatorics.SpinReturn.Positive
