import TetraStereo.Gaussian.ShearFrames

/-!
# Graviterra — keeping the actual frame permutations

The function domain remains fixed. Every relabeling of the components of the
function value is a stage map whose graph is available in the full arithmetic
diagram. Both distinguished maps commute with every relabeling. Thus one may
include the finitely many relabeling graphs in the old parameters alongside
the cuts to retain equivariance in the exchange.
-/

noncomputable section
namespace Graviterra.Shear
open Function Filter Hat

variable {I : Type} [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop)

def relabelOp (σ : I → I) : Operators (gaussian I u hu) :=
  fun _ => {
    toFun := fun x i => x (σ i)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

def relabel (σ : I → I) := liftEnd (gaussian I u hu) (relabelOp u hu σ)

theorem relabel_apply (σ : I → I) (f : Raw (gaussian I u hu)) :
    relabel u hu σ (realize (gaussian I u hu) f) =
      realize (gaussian I u hu) (fun n w i => f n w (σ i)) := rfl

theorem relabel_comp (σ τ : I → I) :
    relabel u hu σ * relabel u hu τ = relabel u hu (τ ∘ σ) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨f,rfl⟩ := onto (gaussian I u hu) x
  rfl

theorem relabel_id :
    relabel u hu (@id I) = 1 := map_one (liftEnd (gaussian I u hu))

theorem relabel_bijective (σ : Equiv.Perm I) :
    Bijective (relabel u hu σ) := by
  refine bijective_iff_has_inverse.mpr ⟨relabel u hu σ.symm,?_,?_⟩
  · intro x
    change (relabel u hu σ.symm * relabel u hu σ) x = x
    rw [relabel_comp, Equiv.self_comp_symm, relabel_id]
    rfl
  intro x
  change (relabel u hu σ * relabel u hu σ.symm) x = x
  rw [relabel_comp, Equiv.symm_comp_self, relabel_id]
  rfl

theorem shear_relabel (σ : I → I) :
    shear I u hu * relabel u hu σ = relabel u hu σ * shear I u hu := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨f,rfl⟩ := onto (gaussian I u hu) x
  rfl

theorem cuber_relabel (σ : I → I) :
    cuber I u hu * relabel u hu σ = relabel u hu σ * cuber I u hu := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨f,rfl⟩ := onto (gaussian I u hu) x
  rfl

section
variable {V : Type} {L R : V → V}

theorem graph_invariant_iff :
    (∀ v : Bool → V, R (v false) = v true → R ((L ∘ v) false) = (L ∘ v) true) ↔
      ∀ x, L (R x) = R (L x) := by
  constructor
  · intro h x
    exact (h (fun b => if b then R x else x) rfl).symm
  intro h v e
  exact (h (v false)).symm.trans (congrArg L e)

end

#print axioms relabel_bijective
#print axioms shear_relabel
#print axioms cuber_relabel
#print axioms graph_invariant_iff

end Graviterra.Shear
end
