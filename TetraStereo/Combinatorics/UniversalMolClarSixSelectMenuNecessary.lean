import TetraStereo.Combinatorics.UniversalMolClarSixSelectMenuBilinear

/-! # Necessary nonsingular bilinear maps with prescribed input and output dimensions
-/
namespace TetraStereo.Clar.Six.Menu
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

open Matching Support

def Nonsingular (a b k : ℕ) : Prop :=
  ∃ B : RVec (Fin a) →ₗ[ℝ] RVec (Fin b) →ₗ[ℝ] RVec (Fin k),
    ∀ x, x ≠ 0 → ∀ y, y ≠ 0 → B x y ≠ 0

variable {H T I : Type*} [Fintype H] [Fintype T] [Fintype I] {a b k : ℕ}

theorem room (t : Fintype.card T ≤ k) :
    ∃ P : RVec T →ₗ[ℝ] RVec (Fin k), Function.Injective P := by
  let e := (Module.finBasisOfFinrankEq ℝ (RVec T) (Module.finrank_pi ℝ)).equivFun
  exact ⟨(pad _ k).comp e.toLinearMap,(pad_inj t).comp e.injective⟩

omit [Fintype T] [Fintype H] in
def adapt (B : RVec H →ₗ[ℝ] RVec H →ₗ[ℝ] RVec T)
    (U : RVec (Fin a) →ₗ[ℝ] RVec H) (V : RVec (Fin b) →ₗ[ℝ] RVec H)
    (P : RVec T →ₗ[ℝ] RVec (Fin k)) :
    RVec (Fin a) →ₗ[ℝ] RVec (Fin b) →ₗ[ℝ] RVec (Fin k) :=
  LinearMap.mk₂ ℝ (fun x y => P (B (U x) (V y)))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

variable [DecidableEq I] {E : I → I → Prop}

theorem necessary (c : Chart E) {L : T → Reading (Bits I)} (h : separates E L)
    (u : a ≤ Fintype.card (Drawing E)) (v : b ≤ Fintype.card (Drawing E))
    (t : Fintype.card T + 1 ≤ k) : Nonsingular a b k := by
  obtain ⟨U,e,_⟩ := subspace (J := Drawing E) ⊤ (p := a) (by simpa using u)
  obtain ⟨V,f,_⟩ := subspace (J := Drawing E) ⊤ (p := b) (by simpa using v)
  obtain ⟨P,g⟩ := room (T := Option T) (k := k) (by simpa using t)
  refine ⟨adapt (bilinear L) ((embed E).comp U) ((embed E).comp V) P,?_⟩
  intro x m y n z
  have s : bilinear L (embed E (U x)) (embed E (V y)) = 0 := g (z.trans (map_zero P).symm)
  have i : embed E (U x) ≠ 0 := by
    rw [←map_zero (embed E)]
    exact fun j => m (e ((embed_inj c j).trans (map_zero U).symm))
  have j : embed E (V y) ≠ 0 := by
    rw [←map_zero (embed E)]
    exact fun l => n (f ((embed_inj c l).trans (map_zero V).symm))
  obtain ⟨r,s,d,o⟩ := collide i j s
  apply d.different
  refine h _ _ ?_ ?_ d.left d.right d.corner d.products o
  · rw [←map_smul (embed E) r,←map_smul (embed E) s]; exact wave_drawn (E := E) _ _
  rw [←map_smul (embed E) r,←map_smul (embed E) s,←map_neg]; exact wave_drawn (E := E) _ _

assert_kernel_only necessary
end
end TetraStereo.Clar.Six.Menu
