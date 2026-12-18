import TetraStereo.Combinatorics.UniversalMolClarTorusActive

/-! # Exact tori for arbitrary nonempty supports

The physical topology uses the full density matrix. A table with
n nonzero labels has exactly n−1 circle parameters, with an explicit
homeomorphism from their ordinary product.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density density_apply)
variable {h : ℕ} {w : Label h → ℂ}

def assemble (a : Active w) (u : Variables a) : pureSet w :=
  ⟨density (vector (superpose (adjust a u))),
    pure_iff.mpr ⟨_,adjust_moduli a u,prepared_density _⟩⟩

theorem assemble_injective (a : Active w) : Function.Injective (assemble a) := by
  intro u v e
  have p : density (vector (superpose (adjust a u))) =
      density (vector (superpose (adjust a v))) := congrArg Subtype.val e
  rw [prepared_density,prepared_density] at p
  apply adjust_injective a
  funext s
  have t := Matrix.ext_iff.mpr (embed_injective _ p) s a.val
  rw [ray_entry,ray_entry,adjust_at,adjust_at,modulus_real] at t
  exact mul_left_cancel₀ (modulus_ne a) t

theorem assemble_surjective (a : Active w) : Function.Surjective (assemble a) := by
  rintro ⟨M,m⟩
  obtain ⟨c,g,rfl⟩ := pure_iff.mp m
  obtain ⟨u,t⟩ := rephase a g
  exact ⟨u,Subtype.ext ((prepared_density _).trans (congrArg (embed h) t))⟩

theorem adjust_continuous (a : Active w) (s : Label h) :
    Continuous (fun u : Variables a => adjust a u s) := by
  by_cases n : w s ≠ 0
  · by_cases e : (⟨s,n⟩ : Active w) ≠ a
    · simp only [adjust,dif_pos n,dif_pos e]
      have m : Continuous (fun u : Variables a => u ⟨⟨s,n⟩,e⟩) := continuous_apply _
      exact (continuous_subtype_val.comp m).mul continuous_const
    simp only [adjust,dif_pos n,dif_neg e]
    exact continuous_const
  simp only [adjust,dif_neg n]
  exact continuous_const

theorem assemble_continuous (a : Active w) : Continuous (assemble a) := by
  have k (x : State h) : Continuous (fun u : Variables a => superpose (adjust a u) x) := by
    simp only [superpose_apply]
    exact continuous_finset_sum _ fun s _ => (adjust_continuous a s).mul continuous_const
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro x y
  simp only [density_apply,Inertia.gram,Fintype.sum_unique,vector]
  exact (k y).star.mul (k x)

def activeTorus (a : Active w) : Variables a ≃ₜ pureSet w := by
  letI : CompactSpace Phase := phase_compact
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (assemble a)
    ⟨assemble_injective a,assemble_surjective a⟩) (assemble_continuous a)

def sparseTorus {n : ℕ} (a : Active w) (k : count w = n) :
    (Fin (n-1) → Phase) ≃ₜ pureSet w :=
  let e : Others a ≃ Fin (n-1) := Fintype.equivFinOfCardEq ((others_count a).trans (by rw [k]))
  (Homeomorph.piCongrLeft (Y := fun _ => Phase) e.symm).trans (activeTorus a)

assert_kernel_only assemble_continuous
assert_kernel_only activeTorus
assert_kernel_only sparseTorus
end
end TetraStereo.Clar.Torus
