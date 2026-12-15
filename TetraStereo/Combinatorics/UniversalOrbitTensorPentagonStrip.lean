import TetraStereo.Combinatorics.UniversalOrbitTensorPentagonRank
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The negative arm is a product chart

The first slope and the closing squared length are global coordinates
on this branch. The product description holds for arbitrary subsets
of [1,2), and every convex window gives paths between all its points.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
open Set Hinge
noncomputable section

def strip (J : Set ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Icc (0:ℝ) (1/2) ∧ p.2 ∈ Ioo (-1:ℝ) 0 ∧ sep p.1 p.2 ∈ J}

def lead (u k : ℝ) := (8-k)*u^2 + (4-k)

def negArm (u k : ℝ) :=
  (4*u - Real.sqrt (16*u^2 - lead u k * ((4-k)*u^2-k))) / lead u k

variable {u v k : ℝ} {J : Set ℝ}

theorem lead_pos (u : ℝ) (hk : k < 2) : 0 < lead u k :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by linarith only [hk]) (sq_nonneg u))
    (by linarith only [hk])

theorem negArm_of_sep (hu : 0 ≤ u) (hv : v < 0) (hk : k < 2) (e : sep u v = k) :
    negArm u k = v := by
  have a := lead_pos u hk
  have p : 0 ≤ 4*u - lead u k * v :=
    sub_nonneg.mpr ((mul_neg_of_pos_of_neg a hv).le.trans (by positivity))
  have sq : 16*u^2 - lead u k * ((4-k)*u^2-k) = (4*u - lead u k * v)^2 := by
    have r := (exact_sep ..).mpr e
    unfold residual at r
    unfold lead
    linarith only [congrArg (fun x => ((8-k)*u^2 + (4-k))*x) r]
  unfold negArm
  rw [sq,Real.sqrt_sq p,div_eq_iff a.ne']
  ring

theorem negArm_spec (hu : u ∈ Icc (0:ℝ) (1/2)) (hk : k ∈ Ico (1:ℝ) 2) :
    negArm u k ∈ Ioo (-1:ℝ) 0 ∧ sep u (negArm u k) = k := by
  obtain ⟨v,hv,r⟩ := root hk.1 hk.2 hu
  have e := (exact_sep ..).mp r
  rw [negArm_of_sep hu.1 hv.2 hk.2 e]
  exact ⟨hv,e⟩

def stripChart (sub : J ⊆ Ico (1:ℝ) 2) :
    ↥(strip J) ≃ₜ ↥(Icc (0:ℝ) (1/2) ×ˢ J) where
  toFun p := ⟨(p.val.1,sep p.val.1 p.val.2),p.property.1,p.property.2.2⟩
  invFun q := ⟨(q.val.1,negArm q.val.1 q.val.2),by
    have g := negArm_spec q.property.1 (sub q.property.2)
    exact ⟨q.property.1,g.1,g.2.symm ▸ q.property.2⟩⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl (negArm_of_sep p.property.1.1 p.property.2.1.2
      (sub p.property.2.2).2 rfl)
  right_inv q := by
    apply Subtype.ext
    exact Prod.ext rfl (negArm_spec q.property.1 (sub q.property.2)).2
  continuous_toFun := by
    apply Continuous.subtype_mk
    have c : Continuous (fun p : strip J => hinge p.val) :=
      continuous_hinge.comp continuous_subtype_val
    have cs : Continuous spanSq := by unfold spanSq; fun_prop
    exact Continuous.prodMk (continuous_fst.comp continuous_subtype_val) (cs.comp c)
  continuous_invFun := by
    apply Continuous.subtype_mk
    have nz (q : ↥(Icc (0:ℝ) (1/2) ×ˢ J)) : lead q.val.1 q.val.2 ≠ 0 :=
      (lead_pos _ (sub q.property.2).2).ne'
    unfold negArm lead
    exact Continuous.prodMk (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) nz)

theorem strip_join (sub : J ⊆ Ico (1:ℝ) 2) (cv : Convex ℝ J) {p q : ℝ × ℝ}
    (hp : p ∈ strip J) (hq : q ∈ strip J) : JoinedIn (strip J) p q := by
  let c := stripChart sub
  let x : strip J := ⟨p,hp⟩
  let y : strip J := ⟨q,hq⟩
  have prod : Convex ℝ (Icc (0:ℝ) (1/2) ×ˢ J) := (convex_Icc ..).prod cv
  have path : Joined (c x) (c y) :=
    (JoinedIn.of_segment_subset (prod.segment_subset (c x).property (c y).property)).joined_subtype
  apply (joinedIn_iff_joined hp hq).mpr
  have lift : Joined (c.symm (c x)) (c.symm (c y)) := ⟨path.somePath.map c.symm.continuous⟩
  rwa [c.symm_apply_apply,c.symm_apply_apply] at lift

theorem strip_contractible (sub : J ⊆ Ico (1:ℝ) 2) (cv : Convex ℝ J)
    (ne : J.Nonempty) : ContractibleSpace ↥(strip J) := by
  apply (stripChart sub).contractibleSpace_iff.mpr
  have prod : Convex ℝ (Icc (0:ℝ) (1/2) ×ˢ J) := (convex_Icc ..).prod cv
  exact prod.contractibleSpace ((nonempty_Icc.mpr (by norm_num)).prod ne)

assert_kernel_only lead_pos
assert_kernel_only negArm_of_sep
assert_kernel_only negArm_spec
assert_kernel_only stripChart
assert_kernel_only strip_join
assert_kernel_only strip_contractible
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
