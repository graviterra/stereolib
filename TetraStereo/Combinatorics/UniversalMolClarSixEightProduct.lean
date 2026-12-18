import TetraStereo.Combinatorics.UniversalMolClarSixEightTwentySix

/-! # From short moment frames to normalized local product measurements
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {J V : Type*} [Fintype J] [AddCommGroup V] [Module ℂ V]
  {R : J → Dial} {F : V →ₗ[ℂ] Vector J} {m : ℕ} {S : Finset ℂ}

theorem Robust.identifies (w : Robust m S)
    (h : Reads R ((response J).comp F)) (d : cost univ.toList R < m+1) :
    Identifies R F m S := by
  intro x y a b
  obtain ⟨c,e,k⟩ := w.flex.univariate
    (low univ.nodup_toList (response_multi (F x)) d)
    (low univ.nodup_toList (response_multi (F y)) d)
    (fun j => probability_eq R (base_neg _) (a j))
    (fun z u => nonreal_prob R (w.above _ u) (b z u))
  refine ⟨c,e,h.detect ?_⟩
  intro z
  rw [map_smul,Pi.smul_apply]
  exact k z

variable [FiniteDimensional ℂ V]

theorem Robust.product (w : Robust m S)
    (i : Function.Injective F) (q : Module.finrank ℂ V = m+1) :
    ∃ R : J → Dial, cost univ.toList R = m ∧ Identifies R F m S := by
  obtain ⟨R,l,h,_⟩ := segre_exact (A := (response J).comp F) univ.nodup_toList
    (fun x => response_multi (F x)) ((response_inj J).comp i) q (Nat.succ_pos _)
  exact ⟨R,by omega,w.identifies h (by omega)⟩

theorem subspace (U : Submodule ℂ (Vector J)) (l : ℕ)
    (q : Module.finrank ℂ U = 7*2^l+1) :
    ∃ R : J → Dial, ∃ S : Finset ℂ, cost univ.toList R = 7*2^l ∧
      S.card = 2*(7*2^l)-3 ∧ Above S ∧ Identifies R U.subtype (7*2^l) S := by
  obtain ⟨S,w⟩ := tower l
  obtain ⟨R,e,h⟩ := w.product U.subtype_injective q
  exact ⟨R,S,e,w.size,w.above,h⟩

theorem Robust.local (w : Robust m S) (p : 2 ≤ m)
    (i : Function.Injective F) (q : Module.finrank ℂ V = m+1) :
    ∃ W : Fin (4*(m+1)-6) → Rows J,
      (∀ t j, ∑ b, conj (W t j b) * W t j b = 1) ∧
      ∀ x y, (∀ t, Complex.normSq (response J (F x) (W t)) =
          Complex.normSq (response J (F y) (W t))) →
        ∃ c : ℂ, Complex.normSq c = 1 ∧ x = c • y := by
  obtain ⟨R,_,h⟩ := w.product i q
  let A := anchors m ∪ S
  have d : Fintype.card A = 4*(m+1)-6 := by
    rw [Fintype.card_coe,show A = anchors m ∪ S from rfl,
      card_union_of_disjoint (anchor_disjoint w.above),anchor_count,w.size]
    omega
  let e := (Fintype.equivFinOfCardEq d).symm
  refine ⟨fun t => initial R (e t),fun t j => ?_,?_⟩
  · exact (basis_orthogonal R (e t) j false false).trans (if_pos rfl)
  intro x y b
  have u (z : ℂ) (a : z ∈ A) : probability R z (F x) = probability R z (F y) := by
    simpa only [e.apply_symm_apply] using b (e.symm ⟨z,a⟩)
  exact h x y (fun j => u _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j))))
    fun _ a => u _ (mem_union_right _ a)

assert_kernel_only Robust.product
assert_kernel_only subspace
assert_kernel_only Robust.local
end
end TetraStereo.Clar.Six.Eight
