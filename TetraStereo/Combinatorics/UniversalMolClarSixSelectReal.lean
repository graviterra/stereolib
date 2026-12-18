import TetraStereo.Combinatorics.UniversalMolClarSixSelectPrice

/-! # Exactly when the Z table alone identifies its pure state
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Quantum Inertia Six.Selection
open scoped Classical ComplexConjugate
noncomputable section

open Support

variable {v : State → ℂ}

theorem reality (e : gram (vector v) = gram (vector fun x => conj (v x))) : RealRay v := by
  by_cases h : ∀ s, v s = 0
  · exact ⟨1,by simp,by simp [h]⟩
  push Not at h
  obtain ⟨s,n⟩ := h
  refine ⟨conj (v s) / ‖v s‖,?_,?_⟩
  · rw [map_div₀,abs_mass,Complex.normSq_conj,div_self (Complex.normSq_pos.mpr n).ne']
  intro t
  have k := congrFun (congrFun e s) t
  simp only [gram,vector,Fintype.sum_unique,starRingEnd_self_apply] at k
  rw [map_mul,map_div₀,starRingEnd_self_apply,Complex.conj_ofReal,div_mul_eq_mul_div,
    div_mul_eq_mul_div,k]

theorem conjugate_drawn (h : Drawn G.edge (vector v)) :
    Drawn G.edge (vector fun x => conj (v x)) := by
  obtain ⟨a,rfl⟩ := drawn_vector.mp h
  have eq : (fun x => conj (synthesize a x)) = synthesize (fun i => conj (a i)) := by
    funext x
    simp only [synthesize,map_sum,map_mul,Star.bond_real]
  rw [eq]
  exact drawn_target _

theorem identifies_free (h : Drawn G.edge (vector v)) :
    free (data v) true ↔ RealRay v ∧ ¬Exceptional v := by
  constructor
  · intro u
    have q (g) (m : Drawn G.edge (vector g)) (z : SameZ (vector v) (vector g)) :
        gram (vector v) = gram (vector g) :=
      u _ _ ⟨v,h.singlet,rfl,rfl⟩ ⟨g,m.singlet,(data_iff.mpr z).symm,rfl⟩
    refine ⟨reality (q _ (conjugate_drawn h) (labelled_z.mpr ?_)),fun p => ?_⟩
    · exact fun _ => (Complex.normSq_conj _).symm
    obtain ⟨g,m,z,_,n⟩ := pure_alternative p
    exact n (q g m z)
  rintro ⟨r,n⟩ D E d e
  have same {A} (p : consistentWith (data v) A) : gram (vector v) = A := by
    obtain ⟨g,t,z,rfl⟩ := consistentWith_iff.mp p
    exact by_contra fun w => n ((criterion r h).mp ⟨1,vector g,t,z,w⟩)
  exact (same d).symm.trans (same e)

theorem mixed_free (h : Drawn G.edge (vector v)) :
    free (data v) true ↔ ¬ Ambiguous v := by
  constructor
  · intro a t
    obtain ⟨r,n⟩ := (identifies_free h).mp a
    exact n ((criterion r h).mp t)
  rintro n D E d e
  have same {A} (p : consistentWith (data v) A) : gram (vector v) = A := by
    obtain ⟨g,t,z,rfl⟩ := consistentWith_iff.mp p
    exact by_contra fun w => n ⟨1,vector g,t,z,w⟩
  exact (same d).symm.trans (same e)

assert_kernel_only identifies_free
assert_kernel_only mixed_free
end
end TetraStereo.Clar.Patch50.Rigidity
