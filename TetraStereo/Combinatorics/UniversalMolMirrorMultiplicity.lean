import TetraStereo.Combinatorics.UniversalMolMirrorPack
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Prod

/-!
# Multiplicity matters when sites share an observed position

Compression reconstructs a bijection between the original rows even in
the presence of repeated readings. A bijection on ordered pair rows
also determines marginal point multiplicities.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Deck
open Universal.Choice.Orbit.Fingerprint
noncomputable section

variable {I : Type} [Fintype I]

private theorem count_filter {X : Type} (r : I → X) (b : X → Bool) :
    ((Finset.univ.toList.map r).filter b).length = Fintype.card {i // b (r i) = true} := by
  classical
  rw [List.filter_map,List.length_map,Fintype.card_subtype,
    ← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
  congr 1
  ext
  simp

theorem recover {d : ℕ} {r s : I → List ℝ} (hr : ∀ i, (r i).length = d)
    (hs : ∀ i, (s i).length = d) (eq : pack d r = pack d s) :
    ∃ σ : Equiv.Perm I, ∀ i, r i = s (σ i) := by
  classical
  have point (t : I → List ℝ) (h : ∀ i, (t i).length = d) :
      ∀ z ∈ table t, z.length = d := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact h j
  have perm : (table r).Perm (table s) := by
    apply perm_triangle (point r hr) (point s hs) (by simp [table])
    intro a b ha hb
    simp only [table,List.length_map,Finset.length_toList,Finset.card_univ] at ha hb
    exact List.map_inj_left.mp eq (a,b) ((mem_triangle _ _ a b).mpr ⟨ha,hb⟩)
  have e (v : List ℝ) : Fintype.card {i // r i = v} = Fintype.card {i // s i = v} := by
    have k := (perm.filter (fun w => decide (w = v))).length_eq
    rw [table,table,count_filter,count_filter] at k
    simpa using k
  let lift := fun v => Fintype.equivOfCardEq (e v)
  exact ⟨Equiv.ofFiberEquiv lift,fun i => (Equiv.ofFiberEquiv_map lift i).symm⟩

theorem marginal {X : Type} {p q : I → X} (τ : Equiv.Perm (I × I))
    (h : ∀ e, p e.1 = q (τ e).1) : ∃ σ : Equiv.Perm I, ∀ i, p i = q (σ i) := by
  classical
  rcases isEmpty_or_nonempty I with emp|non
  · exact ⟨Equiv.refl I,fun i => isEmptyElim i⟩
  have e (v : X) : Fintype.card {i // p i = v} = Fintype.card {i // q i = v} := by
    let E : {a : I × I // p a.1 = v} ≃ {a : I × I // q a.1 = v} :=
      τ.subtypeEquiv (fun x => by simp only [h])
    have pair : ({i // p i = v} × I) ≃ ({i // q i = v} × I) :=
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun i => p i = v)).symm.trans
        (E.trans (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun i => q i = v)))
    have c := Fintype.card_congr pair
    rw [Fintype.card_prod,Fintype.card_prod] at c
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos c
  let lift := fun v => Fintype.equivOfCardEq (e v)
  exact ⟨Equiv.ofFiberEquiv lift,fun i => (Equiv.ofFiberEquiv_map lift i).symm⟩

assert_kernel_only recover
assert_kernel_only marginal

end
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Deck

