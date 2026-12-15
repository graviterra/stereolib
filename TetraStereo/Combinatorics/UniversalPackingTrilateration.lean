import TetraStereo.Combinatorics.UniversalPackingTrilaterationPlace
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Continuous exact trilateration near a regular realization

An off-plane solution of three squared distance equations has a neighbourhood
in the product of trial and anchor coordinates on which one continuous map
enforces all three equations. It fixes the starting solution. The only
regularity test at the solution is a nonzero oriented volume.
-/

namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip Filter Topology
open scoped InnerProductSpace
noncomputable section

namespace Tri
variable {X : Type} [TopologicalSpace X] {u v f : X → V} {p : X}

theorem cp_continuous (cu : Continuous u) (cv : Continuous v) :
    Continuous (fun z => cp (u z) (v z)) := by
  unfold cp
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  have a (k) := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp cu
  have b (k) := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp cv
  fin_cases i
  · exact ((a 1).mul (b 2)).sub ((a 2).mul (b 1))
  · exact ((a 2).mul (b 0)).sub ((a 0).mul (b 2))
  exact ((a 0).mul (b 1)).sub ((a 1).mul (b 0))

theorem foot_continuousAt (r s t : ℝ) (cu : Continuous u) (cv : Continuous v)
    (nz : cp (u p) (v p) ≠ 0) :
    ContinuousAt (fun z => foot r s t (u z) (v z)) p := by
  have cn := cp_continuous cu cv
  have ca : Continuous (fun z => moment r s (u z)) := by unfold moment; fun_prop
  have cb : Continuous (fun z => moment r t (v z)) := by unfold moment; fun_prop
  have ne := pow_ne_zero 2 (norm_ne_zero_iff.mpr nz)
  exact ((cn.norm.pow 2).continuousAt.inv₀ ne).smul
    (cp_continuous cn ((cb.smul cu).sub (ca.smul cv))).continuousAt

theorem offset_continuousAt (cf : Continuous f) (cu : Continuous u) (cv : Continuous v)
    (nz : cp (u p) (v p) ≠ 0) :
    ContinuousAt (fun z => offset (f z) (u z) (v z)) p := by
  have cn := cp_continuous cu cv
  have cd : Continuous (fun z => ⟪cp (u z) (v z),f z⟫_ℝ) := by fun_prop
  have ne := pow_ne_zero 2 (norm_ne_zero_iff.mpr nz)
  exact ((cn.norm.pow 2).continuousAt.inv₀ ne).smul (cd.smul cn).continuousAt

assert_kernel_only cp_continuous
assert_kernel_only foot_continuousAt
assert_kernel_only offset_continuousAt
end Tri

theorem tri_spec {r s t : ℝ} {x a b c : V}
    (ha : ‖x-a‖^2 = r) (hb : ‖x-b‖^2 = s) (hc : ‖x-c‖^2 = t)
    (reg : det (x-a) (b-a) (c-a) ≠ 0) :
    tri r s t x a b c = x ∧
    ContinuousAt (fun z : V × V × V × V => tri r s t z.1 z.2.1 z.2.2.1 z.2.2.2) (x,a,b,c) ∧
    ∀ᶠ z : V × V × V × V in 𝓝 (x,a,b,c),
      ‖tri r s t z.1 z.2.1 z.2.2.1 z.2.2.2 - z.2.1‖^2 = r ∧
      ‖tri r s t z.1 z.2.1 z.2.2.1 z.2.2.2 - z.2.2.1‖^2 = s ∧
      ‖tri r s t z.1 z.2.1 z.2.2.1 z.2.2.2 - z.2.2.2‖^2 = t := by
  have hs : ‖(x-a)-(b-a)‖^2 = s := by rwa [sub_sub_sub_cancel_right]
  have ht : ‖(x-a)-(c-a)‖^2 = t := by rwa [sub_sub_sub_cancel_right]
  refine ⟨?_,?_⟩
  · rw [tri,Tri.fixed ha hs ht reg,add_sub_cancel]
  let p := (x,a,b,c)
  let f : V × V × V × V → V := fun z => z.1 - z.2.1
  let u : V × V × V × V → V := fun z => z.2.2.1 - z.2.1
  let v : V × V × V × V → V := fun z => z.2.2.2 - z.2.1
  have cf : Continuous f := by unfold f; fun_prop
  have cu : Continuous u := by unfold u; fun_prop
  have cv : Continuous v := by unfold v; fun_prop
  obtain ⟨nz,no⟩ := Tri.regular reg
  have cn := Tri.cp_continuous cu cv
  have cw := Tri.offset_continuousAt (p:=p) cf cu cv nz
  have ch := Tri.foot_continuousAt (p:=p) r s t cu cv nz
  have cy : ContinuousAt (fun z => r - ‖Tri.foot r s t (u z) (v z)‖^2) p :=
    continuousAt_const.sub (ch.norm.pow 2)
  have pos : 0 < r - ‖Tri.foot r s t (u p) (v p)‖^2 := by
    rw [Tri.height_at ha hs ht nz]
    exact pow_pos (norm_pos_iff.mpr no) 2
  constructor
  · have ca : ContinuousAt (fun z : V × V × V × V => z.2.1) p := by fun_prop
    have ratio := cy.div (cw.norm.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr no))
    exact ca.add (ch.add (ratio.sqrt.smul cw))
  have good := cy.eventually (lt_mem_nhds pos)
  filter_upwards [cn.continuousAt.eventually_ne (x:=p) nz,cw.eventually_ne no,good]
    with z hn hw hy
  exact tri_places hn hw hy.le

assert_kernel_only tri_spec
end
end TetraStereo.Combinatorics.Universal.Packing
