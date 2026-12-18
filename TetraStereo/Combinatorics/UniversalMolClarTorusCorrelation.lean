import TetraStereo.Combinatorics.UniversalMolClarTorusCompression

/-! # Every active diagonal realizes the entire complex elliptope

The physical solution set is linearly, homeomorphically and
rank-preservingly identified with the set of correlation matrices
of size equal to the number of active code coordinates.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open scoped Matrix ComplexOrder
variable {h n : ℕ} {w : Label h → ℂ}

def elliptope (n : ℕ) : Set (Square n) := {M | M.PosSemidef ∧ ∀ i, M i i = 1}

def insertRows (e : Fin n ≃ Active w) : Square n →ₗ[ℂ] Coord h where
  toFun M := spread e * M * (spread e)ᴴ
  map_add' M N := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' a M := by rw [Matrix.mul_smul,Matrix.smul_mul];rfl

def removeRows (e : Fin n ≃ Active w) : Coord h →ₗ[ℂ] Square n where
  toFun A := gather e * A * (gather e)ᴴ
  map_add' A B := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' a A := by rw [Matrix.mul_smul,Matrix.smul_mul];rfl

theorem insert_mem (e : Fin n ≃ Active w) {M : Square n} (m : M ∈ elliptope n) :
    insertRows e M ∈ body w := by
  refine ⟨m.1.mul_mul_conjTranspose_same _,fun s => ?_⟩
  change (spread e * M * (spread e)ᴴ) s s = _
  rw [diag_entry]
  by_cases z : w s = 0
  · simp [Matrix.mul_apply,spread,z]
  obtain ⟨i,q⟩ := e.surjective ⟨s,z⟩
  rw [← show (e i).val = s from congrArg Subtype.val q,spread_entry,m.2,mul_one,
    Complex.mul_conj]

theorem remove_mem (e : Fin n ≃ Active w) {A : Coord h} (m : A ∈ body w) :
    removeRows e A ∈ elliptope n := by
  refine ⟨m.1.mul_mul_conjTranspose_same _,fun i => ?_⟩
  change (gather e * A * (gather e)ᴴ) i i = _
  rw [gather_entry,m.2,diag_entry,← Complex.mul_conj,← mul_assoc,
    inv_mul_cancel₀ (e i).property,one_mul,map_inv₀,mul_inv_cancel₀]
  simpa using (e i).property

def transmit (e : Fin n ≃ Active w) := (embed h).comp (insertRows e)
def receive (e : Fin n ≃ Active w) := (removeRows e).comp (restrict h)

theorem receive_transmit (e : Fin n ≃ Active w) (M : Square n) :
    receive e (transmit e M) = M := by
  rw [receive,transmit,LinearMap.comp_apply,LinearMap.comp_apply,restrict_embed]
  exact recover_square (gather_left e) _

theorem transmit_rank (e : Fin n ≃ Active w) (M : Square n) :
    (transmit e M).rank = M.rank := by
  rw [transmit,LinearMap.comp_apply,embed_rank]
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  conv_lhs => rw [← recover_square (gather_left e) M]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem transmit_onto (e : Fin n ≃ Active w) :
    Set.BijOn (transmit e) (elliptope n) (mixed w) := by
  refine ⟨fun _ m => (embed_onto _).mapsTo (insert_mem e m),
    (Function.LeftInverse.injective (receive_transmit e)).injOn,?_⟩
  intro M m
  obtain ⟨A,a,rfl⟩ := (embed_onto _).surjOn m
  exact ⟨removeRows e A,remove_mem e a,congrArg (embed h) (restore e a)⟩

theorem receive_mem (e : Fin n ≃ Active w) {A} (m : A ∈ mixed w) :
    receive e A ∈ elliptope n := by
  obtain ⟨M,p,rfl⟩ := (transmit_onto e).surjOn m
  rwa [receive_transmit]

def elliptopeEquiv (e : Fin n ≃ Active w) : elliptope n ≃ₜ mixed w where
  toFun X := ⟨transmit e X.val,(transmit_onto e).mapsTo X.property⟩
  invFun Y := ⟨receive e Y.val,receive_mem e Y.property⟩
  left_inv X := Subtype.ext (receive_transmit e _)
  right_inv := by
    rintro ⟨Y,m⟩
    obtain ⟨X,_,rfl⟩ := (transmit_onto e).surjOn m
    exact Subtype.ext (congrArg (transmit e) (receive_transmit e X))
  continuous_toFun := Continuous.subtype_mk
    ((transmit e).continuous_of_finiteDimensional.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    ((receive e).continuous_of_finiteDimensional.comp continuous_subtype_val) _

assert_kernel_only transmit_rank
assert_kernel_only transmit_onto
assert_kernel_only elliptopeEquiv
end
end TetraStereo.Clar.Torus
