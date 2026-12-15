import TetraStereo.Combinatorics.UniversalShape

/-!
# Four scalar entries per site for one noncollinear angle

Use distances to three fixed sites a,b,c and one signed determinant per
site. The first placement must have noncollinear a,b,c. Matching the
entries then forces equality of the full Gram matrices, without assuming
anything about the second placement. The tetrahedral angle at a gives
the required strict inequality automatically.
-/

namespace TetraStereo.Combinatorics.UniversalStereo

open HexagonStrip HexagonCage HexagonOrbit Universal UniversalCarbon
open scoped InnerProductSpace

variable {I : Type} (a b c : I)

def angleOK (p : I → V) : Prop :=
  ‖p b-p a‖^2 * ‖p c-p a‖^2 ≠ ⟪p b-p a,p c-p a⟫_ℝ^2

def angleTest : Formula (Coord I) :=
  let dot := innerExpr (minus (position b) (position a)) (minus (position c) (position a))
  .not (.eq (pairSquare b a * pairSquare c a) (dot*dot))

theorem angleTest_iff (x : Coord I → ℝ) :
    (angleTest a b c).Holds x ↔ angleOK a b c (decode x) := by
  simp [angleTest,angleOK,decode,sq]

theorem angleOK_tetrahedral (p : I → V) (ab : ‖p b-p a‖^2 = 1) (ac : ‖p c-p a‖^2 = 1)
    (bc : ‖p b-p c‖^2 = 8/3) : angleOK a b c p := by
  have e := norm_sub_sq_real (p b-p a) (p c-p a)
  rw [sub_sub_sub_cancel_right,bc,ab,ac] at e
  have dot : ⟪p b-p a,p c-p a⟫_ℝ = -1/3 := by linarith only [e]
  norm_num [angleOK,ab,ac,dot]

theorem angleOK_bonds {G : I → I → Prop} {hands : List (Hand I)} {p : I → V}
    (m : Model G hands p) (ab : G a b) (ac : G a c) (bc : b ≠ c) : angleOK a b c p :=
  angleOK_tetrahedral a b c p (by rw [norm_sub_rev]; exact m.bond a b ab)
    (by rw [norm_sub_rev]; exact m.bond a c ac) (m.span a b c ab ac bc)

def SameFour (p q : I → V) : Prop :=
  (∀ i, ‖p i-p a‖^2 = ‖q i-q a‖^2) ∧
  (∀ i, ‖p i-p b‖^2 = ‖q i-q b‖^2) ∧
  (∀ i, ‖p i-p c‖^2 = ‖q i-q c‖^2) ∧
  ∀ i, volumeAt a p b c i = volumeAt a q b c i

variable {a b c} {p q : I → V}

theorem proper_sameFour (h : Proper p q) (a b c : I) : SameFour a b c p q := by
  obtain ⟨d,v⟩ := (sameShape_iff a p q).mpr h
  exact ⟨fun i => d i a,fun i => d i b,fun i => d i c,v b c⟩

private theorem dot_row (ha : ∀ i, ‖p i-p a‖^2 = ‖q i-q a‖^2)
    (hb : ∀ i, ‖p i-p b‖^2 = ‖q i-q b‖^2) (i : I) :
    ⟪p b-p a,p i-p a⟫_ℝ = ⟪q b-q a,q i-q a⟫_ℝ := by
  have e := norm_sub_sq_real (p i-p a) (p b-p a)
  have f := norm_sub_sq_real (q i-q a) (q b-q a)
  rw [sub_sub_sub_cancel_right,ha,ha,hb,real_inner_comm] at e
  rw [sub_sub_sub_cancel_right,real_inner_comm] at f
  linarith only [e,f]

theorem SameFour.proper (h : SameFour a b c p q) (good : angleOK a b c p) :
    Proper p q := by
  have gb := dot_row h.1 h.2.1
  have gc := dot_row h.1 h.2.2.1
  -- Only the anchored determinants against b,c were measured. Two
  -- direct alignments and the nonzero Gram determinant suffice.
  let u := fun i => p i-p a
  let v := fun i => q i-q a
  have length (i) : ‖u i‖ = ‖v i‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h.1 i)
  obtain ⟨R,hr,_,rb⟩ := Shape.align 0 (u b) (v b) (length b) (by simp)
  have bc : ⟪v b,R (u c)⟫_ℝ = ⟪v b,v c⟫_ℝ := by
    calc
      _ = ⟪R (u b),R (u c)⟫_ℝ := by rw [rb]
      _ = _ := (R.inner_map_map _ _).trans (gb c)
  obtain ⟨S,hs,sb,sc⟩ := Shape.align (v b) (R (u c)) (v c)
    ((R.norm_map _).trans (length c)) bc
  let M := R.trans S
  have mb : M (u b) = v b := by change S (R (u b)) = _; rw [rb,sb]
  have mc : M (u c) = v c := sc
  have direct : Shape.Direct M := hr.trans hs
  have match' (i) : M (u i) = v i := by
    let z := M (u i) - v i
    have orth (j) (aligned : M (u j) = v j)
        (dot : ⟪u j,u i⟫_ℝ = ⟪v j,v i⟫_ℝ) : ⟪v j,z⟫_ℝ = 0 := by
      rw [show z = M (u i) - v i from rfl,inner_sub_right]
      apply sub_eq_zero.mpr
      calc
        _ = ⟪M (u j),M (u i)⟫_ℝ := by rw [aligned]
        _ = _ := (M.inner_map_map _ _).trans dot
    have dz : det (v b) (v c) z = 0 := by
      have e : det (v b) (v c) (M (u i)) = det (v b) (v c) (v i) := by
        calc
          _ = det (M (u b)) (M (u c)) (M (u i)) := by rw [mb,mc]
          _ = _ := (direct _ _ _).trans (h.2.2.2 i)
      have diff (x y : V) : det (v b) (v c) (x-y) =
          det (v b) (v c) x - det (v b) (v c) y := by simp [det]; ring
      rw [show z = M (u i) - v i from rfl,diff,e,sub_self]
    have id := mixed_gram (v b) (v c) z (v b) (v c) z
    rw [dz,orth b mb (gb i),orth c mc (gc i),real_inner_comm (v b) (v c),real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at id
    have ne : ‖v b‖^2 * ‖v c‖^2 - ⟪v b,v c⟫_ℝ^2 ≠ 0 := by
      apply sub_ne_zero.mpr
      rw [← length,← length]
      unfold v
      rw [← gb]
      exact good
    apply sub_eq_zero.mp
    change z = 0
    by_contra nz
    apply mul_ne_zero ne (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz))
    linear_combination -id
  refine ⟨M,q a - M (p a),direct,fun i => ?_⟩
  have e := match' i
  unfold u v at e
  rw [map_sub] at e
  linear_combination (norm := module) e

def shape4 (atoms : List I) (a b c : I) : List (Expr (Coord I)) :=
  atoms.flatMap fun i =>
    [pairSquare i a,pairSquare i b,pairSquare i c,anchoredVolume a b c i]

section

variable (atoms : List I) (full : ∀ i, i ∈ atoms) (a b c : I)

@[simp] theorem length_shape4 : (shape4 atoms a b c).length = 4 * atoms.length := by
  induction atoms with
  | nil => rfl
  | cons i is ih =>
    rw [shape4,List.flatMap_cons,List.length_append,← shape4,ih,List.length_cons]
    simp only [List.length_cons,List.length_nil]
    omega

include full

theorem shape4_radial (i : I) : pairSquare i a ∈ shape4 atoms a b c :=
  List.mem_flatMap.mpr ⟨i,full i,by simp⟩

theorem shape4_equal (x y : Coord I → ℝ) :
    (shape4 atoms a b c).map (Expr.eval x) = (shape4 atoms a b c).map (Expr.eval y) ↔
      SameFour a b c (decode x) (decode y) := by
  rw [List.map_inj_left]
  constructor
  · intro h
    have row (i : I) : ‖decode x i-decode x a‖^2 = ‖decode y i-decode y a‖^2 ∧
        ‖decode x i-decode x b‖^2 = ‖decode y i-decode y b‖^2 ∧
        ‖decode x i-decode x c‖^2 = ‖decode y i-decode y c‖^2 ∧
        volumeAt a (decode x) b c i = volumeAt a (decode y) b c i := by
      simp only [← eval_pairSquare,← eval_anchoredVolume]
      refine ⟨h _ ?_,h _ ?_,h _ ?_,h _ ?_⟩ <;>
        exact List.mem_flatMap.mpr ⟨i,full i,by simp⟩
    exact ⟨fun i => (row i).1,fun i => (row i).2.1,fun i => (row i).2.2.1,
      fun i => (row i).2.2.2⟩
  rintro ⟨da,db,dc,dv⟩ e he
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> simp [da,db,dc,dv]

theorem shape4_iff (x y : Coord I → ℝ) (good : angleOK a b c (decode x)) :
    (shape4 atoms a b c).map (Expr.eval x) = (shape4 atoms a b c).map (Expr.eval y) ↔
      Proper (decode x) (decode y) := by
  rw [shape4_equal atoms full]
  exact ⟨fun h => h.proper good,fun m => proper_sameFour m a b c⟩

end

assert_kernel_only angleTest_iff
assert_kernel_only angleOK_bonds
assert_kernel_only SameFour.proper
assert_kernel_only length_shape4
assert_kernel_only shape4_iff

end TetraStereo.Combinatorics.UniversalStereo
