import TetraStereo.Combinatorics.UniversalShapeRigid
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Moving along the proper orthogonal group

By Cartan–Dieudonné, write an orthogonal transformation as a product
of reflections. Deform each nonzero normal to the same fixed vector
without passing through zero. The final product is either the identity
or a single reflection. For a proper motion the latter would make the
determinant of a moving orthonormal frame pass through zero.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Shape

open HexagonStrip HexagonOrbit Submodule
open scoped InnerProductSpace unitInterval

noncomputable section

private def plane (n : V) : Motion := (ℝ ∙ n)ᗮ.reflection

private theorem plane_cont {n v : I → V} (hn : Continuous n) (hv : Continuous v)
    (nz : ∀ t, n t ≠ 0) : Continuous (fun t => plane (n t) (v t)) := by
  simp only [plane,reflection_orthogonal_apply,reflection_singleton_apply,
    RCLike.ofReal_real_eq_id,id_eq,two_smul]
  have r := (hn.inner hv).div (hn.norm.pow 2)
    (fun t => pow_ne_zero 2 (norm_ne_zero_iff.mpr (nz t)))
  exact (((r.smul hn).add (r.smul hn)).sub hv).neg

set_option maxHeartbeats 400000 in
private theorem deformProduct (l : List V) (e : V) (ne : e ≠ 0) :
    ∃ R : I → Motion, (R 0 = 1 ∨ R 0 = plane e) ∧ R 1 = (l.map plane).prod ∧
      ∀ v : I → V, Continuous v → Continuous (fun t => R t (v t)) := by
  induction l with
  | nil => exact ⟨fun _ => 1,Or.inl rfl,rfl,fun _ h => h⟩
  | cons n l ih =>
    obtain ⟨R,h0,h1,hc⟩ := ih
    rw [List.map_cons,List.prod_cons]
    by_cases zero : n = 0
    · have id : plane n = 1 := by
        apply LinearIsometryEquiv.ext
        intro v
        exact reflection_mem_subspace_eq_self
          (mem_orthogonal_singleton_iff_inner_left.mpr (by simp [zero]))
      rw [id,one_mul]
      exact ⟨R,h0,h1,hc⟩
    have rank : 1 < Module.rank ℝ V := Module.one_lt_rank_of_one_lt_finrank (by norm_num [V])
    obtain ⟨p,hp⟩ := (isPathConnected_compl_singleton_of_one_lt_rank rank 0).joinedIn
      e ne n zero
    refine ⟨fun t => plane (p t) * R t,?_,by simp only [p.target,h1],?_⟩
    · simp only [p.source]
      rcases h0 with h|h
      · exact Or.inr (by rw [h,mul_one])
      · rw [h]
        exact Or.inl (reflection_mul_reflection _)
    intro v hv
    change Continuous (fun t => plane (p t) (R t (v t)))
    exact plane_cont (n := fun t => p t) p.continuous (hc v hv) (fun t => hp t)

theorem rotationPath (R : Motion) (proper : Direct R) :
    ∃ S : I → Motion, S 0 = 1 ∧ S 1 = R ∧
      ∀ v : I → V, Continuous v → Continuous (fun t => S t (v t)) := by
  let e : V := !₂[1,0,0]
  let u : V := !₂[0,1,0]
  let v : V := !₂[0,0,1]
  have ne : e ≠ 0 := by
    intro h
    have bad := congrArg (fun x : V => x 0) h
    norm_num [e] at bad
  obtain ⟨l,_,hl⟩ := R.reflections_generate_dim
  obtain ⟨S,h0,h1,hc⟩ := deformProduct l e ne
  have endpt : S 1 = R := h1.trans hl.symm
  refine ⟨S,?_,endpt,hc⟩
  rcases h0 with h|h
  · exact h
  let d (t : I) := det (S t e) (S t u) (S t v)
  have cd : Continuous d := by
    have a := hc (fun _ => e) continuous_const
    have b := hc (fun _ => u) continuous_const
    have c := hc (fun _ => v) continuous_const
    unfold d det
    fun_prop
  have standard : det e u v = 1 := by
    norm_num [det,e,u,v]
    rfl
  have d1 : d 1 = 1 := by
    rw [show d 1 = det (S 1 e) (S 1 u) (S 1 v) from rfl,endpt,proper]
    exact standard
  have fix (w : V) (hw : ⟪w,e⟫_ℝ = 0) : plane e w = w :=
    reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_left.mpr hw)
  have d0 : d 0 = -1 := by
    unfold d
    rw [h,fix u (by simp [u,e,PiLp.inner_apply,Fin.sum_univ_succ]),
      fix v (by simp [v,e,PiLp.inner_apply,Fin.sum_univ_succ]),plane,
      reflection_orthogonalComplement_singleton_eq_neg]
    norm_num [det,e,u,v]
    rfl
  obtain ⟨t,ht⟩ := intermediate_value_univ₂ (a := 0) (b := 1) (g := fun _ => (0 : ℝ))
    cd continuous_const (by rw [d0]; norm_num) (by rw [d1]; norm_num)
  have hh := mixed_gram (S t e) (S t u) (S t v) (S t e) (S t u) (S t v)
  unfold d at ht
  simp only [ht,zero_mul,LinearIsometryEquiv.inner_map_map] at hh
  rw [← mixed_gram] at hh
  norm_num [standard] at hh

assert_kernel_only rotationPath

end
end TetraStereo.Combinatorics.UniversalStereo.Shape
