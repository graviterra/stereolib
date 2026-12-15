import TetraStereo.Combinatorics.UniversalAtlasAlign

/-!
# A proper frame from two independent anchor differences

The two alignments in Atlas.align_three can be performed directly
from the Gram entries. Fix the first axis, then place the second
anchor in the first two coordinates without a reflection. Every
other site has two determined coordinates and one squared height.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane
open HexagonStrip HexagonCage
open scoped InnerProductSpace

namespace Frame

variable {b c v : V} {U W s x y h : ℝ}

private theorem dot_xyz (v w : V) :
    ⟪v,w⟫_ℝ = v 0*w 0 + v 1*w 1 + v 2*w 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ]
  ring

theorem align (bb : ‖b‖^2 = U^2) (bc : ⟪b,c⟫_ℝ = s*U^2)
    (cc : ‖c‖^2 = s^2*U^2 + W^2) :
    ∃ R : Shape.Motion, Shape.Direct R ∧
      R b = !₂[U,0,0] ∧ R c = !₂[s*U,W,0] := by
  let B : V := !₂[U,0,0]
  let C : V := !₂[s*U,W,0]
  have lenB : ‖b‖ = ‖B‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [bb,← real_inner_self_eq_norm_sq,dot_xyz]
    simp [B,sq]
  have lenC : ‖c‖ = ‖C‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [cc,← real_inner_self_eq_norm_sq,dot_xyz]
    simp [C]
    ring
  obtain ⟨R,dr,_,rb⟩ := Shape.align 0 b B lenB (by simp)
  have ip : ⟪B,R c⟫_ℝ = ⟪B,C⟫_ℝ := by
    rw [← rb,R.inner_map_map,bc,rb,dot_xyz]
    simp [B,C]
    ring
  obtain ⟨S,ds,sb,sc⟩ := Shape.align B (R c) C ((R.norm_map c).trans lenC) ip
  exact ⟨R.trans S,dr.trans ds,(congrArg S rb).trans sb,sc⟩

theorem coordinates {R : Shape.Motion} (hu : 0 < U) (hw : 0 < W)
    (rb : R b = !₂[U,0,0]) (rc : R c = !₂[s*U,W,0])
    (bv : ⟪b,v⟫_ℝ = x*U^2) (cv : ⟪c,v⟫_ℝ = s*x*U^2 + y*W^2)
    (vv : ‖v‖^2 = x^2*U^2 + y^2*W^2 + h) :
    R v 0 = x*U ∧ R v 1 = y*W ∧ (R v 2)^2 = h := by
  have X := (R.inner_map_map b v).trans bv
  rw [rb,dot_xyz] at X
  simp at X
  have a : R v 0 = x*U := by
    apply mul_left_cancel₀ hu.ne'
    linarith only [X]
  have Y := (R.inner_map_map c v).trans cv
  rw [rc,dot_xyz,a] at Y
  simp at Y
  have d : R v 1 = y*W := by
    apply mul_left_cancel₀ hw.ne'
    linarith only [Y]
  have Z : ‖R v‖^2 = x^2*U^2 + y^2*W^2 + h := by rw [R.norm_map,vv]
  rw [← real_inner_self_eq_norm_sq,dot_xyz,a,d] at Z
  exact ⟨a,d,by linarith only [Z]⟩

end Frame

variable {I : Type} {p q : I → V}

theorem proper_distances (m : Proper p q) (i j : I) :
    ‖p i-p j‖^2 = ‖q i-q j‖^2 :=
  ((sameShape_iff i p q).mpr m).1 i j

theorem proper_requests (m : Proper p q) (c : Constraint I) :
    c.Holds p ↔ c.Holds q := by
  by_cases metric : Atlas.IsMetric c
  · exact Atlas.nonhand metric (fun i _ j _ => proper_distances m i j)
  cases c <;> simp only [Atlas.IsMetric] at metric <;> try exact (metric trivial).elim
  next a i j k s =>
    change s.accepts (volumeAt a p i j k) ↔ s.accepts (volumeAt a q i j k)
    rw [((sameShape_iff a p q).mpr m).2 i j k]

theorem proper_injective (m : Proper p q) :
    Function.Injective p ↔ Function.Injective q := by
  obtain ⟨R,b,_,e⟩ := m
  have agree (i j : I) : q i = q j ↔ p i = p j := by
    rw [← e,← e,add_left_inj,R.injective.eq_iff]
  simp only [Function.Injective,agree]

theorem proper_realizes (m : Proper p q) (cs : List (Constraint I)) :
    Realizes cs p ↔ Realizes cs q := by
  simp only [Realizes,proper_injective m,proper_requests m]

assert_kernel_only Frame.align
assert_kernel_only Frame.coordinates
assert_kernel_only proper_distances
assert_kernel_only proper_requests
assert_kernel_only proper_injective
assert_kernel_only proper_realizes
end TetraStereo.Combinatorics.UniversalStereo.Plane
