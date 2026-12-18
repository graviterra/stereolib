import TetraStereo.Combinatorics.UniversalMolClarSixRankCompact

/-! # Separation of orthogonal conjugate pairs is open under arbitrary product perturbations
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Menu Quantum
variable {I H K : Type*} [Fintype H] {F : (I → ℂ) →ₗ[ℂ] Curve.Vector H}

def Separates (F : (I → ℂ) →ₗ[ℂ] Curve.Vector H) (W : K → Rows H) :=
  ∀ x y, Rivals (F x) (F y) → (∀ k, event (W k) (F x) = event (W k) (F y)) → False

theorem event_cont {D : Type*} [TopologicalSpace D] {w : D → Rows H}
    {x : D → Curve.Vector H} (a : Continuous w) (b : Continuous x) :
    Continuous (fun t => event (w t) (x t)) := by
  simp only [event,Complex.normSq_eq_norm_sq,response_at]
  fun_prop

theorem separates_open (F : (I → ℂ) →ₗ[ℂ] Curve.Vector H) (K : Type*) :
    IsOpen {W : K → Rows H | Separates F W} := by
  let A := pairs (LinearMap.range F)
  let T := {t : (K → Rows H) × A |
    ∀ k, event (t.1 k) t.2.val.1 = event (t.1 k) t.2.val.2}
  letI : CompactSpace A := isCompact_iff_compactSpace.mp (pairs_compact _)
  have e : {W : K → Rows H | Separates F W} = (Prod.fst '' T)ᶜ := by
    ext W
    constructor
    · rintro h ⟨⟨V,⟨⟨p,q⟩,a,b,c⟩⟩,t,rfl⟩
      change ∀ k, event (V k) p = event (V k) q at t
      change Separates F V at h
      change Rivals p q at a
      change p ∈ LinearMap.range F at b
      change q ∈ LinearMap.range F at c
      obtain ⟨x,rfl⟩ := b
      obtain ⟨y,rfl⟩ := c
      exact h x y a t
    intro h x y r v
    have m : (F x,F y) ∈ A := ⟨r,⟨x,rfl⟩,⟨y,rfl⟩⟩
    exact h ⟨(W,⟨_,m⟩),v,rfl⟩
  rw [e]
  rw [isOpen_compl_iff]
  apply isClosedMap_fst_of_compactSpace
  unfold T
  rw [Set.setOf_forall]
  apply isClosed_iInter
  intro k
  have u := (continuous_subtype_val (p := fun v => v ∈ A)).comp
    (continuous_snd (X := K → Rows H))
  exact isClosed_eq (event_cont ((continuous_apply k).comp continuous_fst) u.fst)
    (event_cont ((continuous_apply k).comp continuous_fst) u.snd)

omit [Fintype H] in
theorem probe_cont : Continuous (probe (K := K) (H := H)) := by
  apply continuous_pi
  intro i
  exact raw_continuous.comp (continuous_pi fun j => continuous_apply (i,j))

assert_kernel_only separates_open
end
end TetraStereo.Clar.Six.Rank
