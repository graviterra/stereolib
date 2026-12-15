import TetraStereo.Combinatorics.UniversalAtlasSigns
import TetraStereo.Combinatorics.UniversalAtlasHeightPair

/-!
# Placing individual tips over a common triangle

Three points with identical distances can be carried to another such
triple by a proper motion even in the dependent cases. Move the entire
local four-site witness, preserving the supplied signed volume.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip HexagonCage
open scoped InnerProductSpace

variable {I : Type} {p q : I → V} {a b c : I} {D : I → I → ℝ}

theorem align_three (u : TableOn D p [a,b,c]) (v : TableOn D q [a,b,c]) :
    ∃ R : Shape.Motion, Shape.Direct R ∧
      ∀ x ∈ [a,b,c], R (p x-p a) = q x-q a := by
  have length (x) (hx : x ∈ [a,b,c]) : ‖p x-p a‖ = ‖q x-q a‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((u x hx _ List.mem_cons_self).trans (v x hx _ List.mem_cons_self).symm)
  have ip : ⟪p b-p a,p c-p a⟫_ℝ = ⟪q b-q a,q c-q a⟫_ℝ := by
    have x := norm_sub_sq_real (p b-p a) (p c-p a)
    have y := norm_sub_sq_real (q b-q a) (q c-q a)
    rw [sub_sub_sub_cancel_right,u b (by simp) c (by simp),
      length b (by simp),length c (by simp)] at x
    rw [sub_sub_sub_cancel_right,v b (by simp) c (by simp)] at y
    linarith
  obtain ⟨R,dr,_,er⟩ := Shape.align 0 _ _ (length b (by simp)) (by simp)
  have inner : ⟪q b-q a,R (p c-p a)⟫_ℝ = ⟪q b-q a,q c-q a⟫_ℝ := by
    rw [← ip,← er,LinearIsometryEquiv.inner_map_map]
  obtain ⟨S,ds,f,es⟩ := Shape.align (q b-q a) _ _
    ((R.norm_map (p c-p a)).trans (length c (by simp))) inner
  refine ⟨R.trans S,dr.trans ds,fun x hx => ?_⟩
  change S (R (p x-p a)) = _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · simp
  · rw [er,f]
  exact es

variable {cs : List (Constraint I)} {w : Quad I → Bool}

theorem Oriented.tip (h : Oriented D cs w 5) (v : TableOn D p [a,b,c]) (i : I) :
    ∃ y : V, (∀ x ∈ [a,b,c], ‖p x-y‖^2 = D x i) ∧
      decide (0 < det (p b-p a) (p c-p a) (y-p a)) = w ![a,b,c,i] := by
  obtain ⟨t,tab,_,_,bits⟩ := h [a,b,c,i] (by simp)
  have sub : [a,b,c] ⊆ [a,b,c,i] := by simp
  obtain ⟨R,dr,e⟩ := align_three (p := t) (fun x hx y hy => tab x (sub hx) y (sub hy)) v
  refine ⟨R (t i-t a) + p a,?_,?_⟩
  · intro x hx
    rw [show p x - (R (t i - t a) + p a) = p x - p a - R (t i - t a) by abel,
      ← e x hx,← map_sub,sub_sub_sub_cancel_right,R.norm_map]
    exact tab x (sub hx) i (by simp)
  rw [add_sub_cancel_right,← e b (by simp),← e c (by simp),dr]
  exact bits ![a,b,c,i] (show [a,b,c,i] ⊆ [a,b,c,i] from fun _ h => h)

theorem Oriented.place (h : Oriented D cs w 5) (v : TableOn D p [a,b,c]) :
    ∃ t : I → V, (∀ x ∈ [a,b,c], t x = p x) ∧
      (∀ x ∈ [a,b,c], ∀ i, Height.table t x i = D x i) ∧
      ∀ i, decide (0 < Height.vol t a b c i) = w ![a,b,c,i] := by
  choose t eq bits using h.tip v
  have same (x) (hx : x ∈ [a,b,c]) : t x = p x := by
    have z := eq x x hx
    rw [(h.forget.metricData (by decide)).diag] at z
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))).symm
  refine ⟨t,same,fun x hx i => ?_,fun i => ?_⟩
  · rw [Height.table,same x hx]
    exact eq i x hx
  rw [Height.vol,volumeAt,same a (by simp),same b (by simp),same c (by simp)]
  exact bits i

assert_kernel_only align_three
assert_kernel_only Oriented.tip
assert_kernel_only Oriented.place
end TetraStereo.Combinatorics.UniversalStereo.Atlas
