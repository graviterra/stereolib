import TetraStereo.Combinatorics.UniversalMolValenceAxisTilt

/-!
# Exactly two visible arms

With one arm at each end and arbitrary admissible virtual sides, the
best squared alignment is half of one plus the adjusted normal cosine.
Antipodal normals fail even the zero threshold because support is open.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.Tilt
open HexagonStrip OneCenter Universal.Twist MolDirection UniversalCarbon
open Universal
open MolQuery (PointMap Rows)

open scoped InnerProductSpace

private theorem pair_align {a x y : V} (q : ℝ) (ne : a ≠ 0)
    (ox : ⟪a,x⟫_ℝ = 0) (oy : ⟪a,y⟫_ℝ = 0)
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) :
    Align a (![x,x,y,y] : Fin 4 → V) q ↔ -1 < ⟪x,y⟫_ℝ ∧ 2*q-1 ≤ ⟪x,y⟫_ℝ := by
  let r : Fin 4 → V := ![x,x,y,y]
  have only (i : Fin 4) : r i = x ∨ r i = y := by fin_cases i <;> simp [r]
  have norm (i) : ‖r i‖ = 1 := by rcases only i with h | h <;> rw [h] <;> assumption
  have orth (i) : ⟪a,r i⟫_ℝ = 0 := by rcases only i with h | h <;> rw [h] <;> assumption
  rw [margin ne norm orth]
  refine ⟨fun h => h.2 0 2,?_⟩
  rintro ⟨pos,bnd⟩
  have xx : ⟪x,x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,nx,one_pow]
  have yy : ⟪y,y⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,ny,one_pow]
  have xy : ⟪x,y⟫_ℝ ≤ 1 := by simpa [nx,ny] using real_inner_le_norm x y
  have supp : Support a r := by
    refine ⟨x+y,by rw [inner_add_right,ox,oy,add_zero],fun i => ?_⟩
    rw [inner_add_left]
    rcases only i with h | h
    · rw [h,xx,real_inner_comm x y]
      linarith only [pos]
    · rw [h,yy]
      linarith only [pos]
  refine ⟨supp.anchor,?_⟩
  intro i j
  change -1 < ⟪r i,r j⟫_ℝ ∧ 2*q-1 ≤ ⟪r i,r j⟫_ℝ
  rcases only i with hi | hi <;> rcases only j with hj | hj <;>
    simp only [hi,hj,xx,yy,real_inner_comm x y] <;> constructor <;> linarith only [pos,bnd,xy]

private theorem pair_good {a x y : V} (q : ℝ) (ne : a ≠ 0)
    (ox : ⟪a,x⟫_ℝ = 0) (oy : ⟪a,y⟫_ℝ = 0) (nx : x ≠ 0) (ny : y ≠ 0) :
    Good a (![x,x,y,y] : Fin 4 → V) q ↔
      -1 < ⟪unit x,unit y⟫_ℝ ∧ 2*q-1 ≤ ⟪unit x,unit y⟫_ℝ := by
  have ok : ∀ i, (![x,x,y,y] : Fin 4 → V) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [nx,ny]
  have eq : (fun i => unit ((![x,x,y,y] : Fin 4 → V) i)) =
      ![unit x,unit x,unit y,unit y] := by
    funext i
    fin_cases i <;> rfl
  rw [Good,eq,and_iff_right ne,and_iff_right ok]
  exact pair_align q ne (orthUnit ox) (orthUnit oy) (normUnit nx) (normUnit ny)

private theorem duplicate (g : Geometry) (a l r : V) :
    normals g a l (-l) r (-r) =
      ![cp a l,cp a l,adjust g (cp a r),adjust g (cp a r)] := by
  have neg (x : V) : cp a (-x) = -cp a x := by
    ext i
    fin_cases i <;> simp [cp] <;> ring
  have eq (x : V) : adjust (opposite g) (-x) = adjust g x := by
    cases g <;> simp [adjust,opposite]
  rw [normals,neg,neg,neg_neg,eq]

noncomputable def cosine (a l r : V) := ⟪unit (cp a l),unit (cp a r)⟫_ℝ

noncomputable def adjusted (g : Geometry) (x : ℝ) := if g = .Z then x else -x

theorem two_visible (q : ℝ) (g : Geometry) {a l r : V}
    (ne : a ≠ 0) (nl : cp a l ≠ 0) (nr : cp a r ≠ 0) :
    Possible q g a l r none none ↔
      -1 < adjusted g (cosine a l r) ∧ q ≤ (1 + adjusted g (cosine a l r))/2 := by
  have n : adjust g (cp a r) ≠ 0 := by cases g <;> simp [adjust,nr]
  have h : ⟪a,adjust g (cp a r)⟫_ℝ = 0 := by cases g <;> simp [adjust,transverse]
  have c : ⟪unit (cp a l),unit (adjust g (cp a r))⟫_ℝ = adjusted g (cosine a l r) := by
    cases g <;> simp [adjusted,cosine,adjust,unit]
  rw [possible_iff,Reduced,Option.getD_none,Option.getD_none,duplicate,
    pair_good q ne (transverse a l) h nl n,c]
  exact and_congr_right fun _ => by constructor <;> intro x <;> linarith only [x]

/-- Exact ambiguity band for a pair of singleton endpoints. -/
theorem both_readings (q : ℝ) {a l r : V}
    (ne : a ≠ 0) (nl : cp a l ≠ 0) (nr : cp a r ≠ 0) :
    (Possible q .Z a l r none none ∧ Possible q .E a l r none none) ↔
      |cosine a l r| < 1 ∧ 2*q + |cosine a l r| ≤ 1 := by
  rw [two_visible q .Z ne nl nr,two_visible q .E ne nl nr]
  change ((-1 < cosine a l r ∧ q ≤ (1 + cosine a l r)/2) ∧
    -1 < -cosine a l r ∧ q ≤ (1 + -cosine a l r)/2) ↔ _
  rw [add_comm (2*q),← le_sub_iff_add_le,abs_le,abs_lt]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;> constructor <;> constructor <;>
    linarith only [h₁,h₂,h₃,h₄]

/-- Orthogonal normals give exactly the limiting tie. -/
theorem tie {a l r : V} (ne : a ≠ 0) (nl : cp a l ≠ 0) (nr : cp a r ≠ 0) :
    (Possible (1/2) .Z a l r none none ∧ Possible (1/2) .E a l r none none) ↔
      cosine a l r = 0 := by
  rw [both_readings _ ne nl nr]
  constructor
  · rintro ⟨_,h⟩
    exact abs_eq_zero.mp (le_antisymm (by linarith only [h]) (abs_nonneg _))
  · intro h
    rw [h,abs_zero]
    norm_num

assert_kernel_only two_visible
assert_kernel_only both_readings
assert_kernel_only tie

end TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.Tilt
