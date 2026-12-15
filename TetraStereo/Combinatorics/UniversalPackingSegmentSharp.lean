import TetraStereo.Combinatorics.UniversalPackingSegmentRigid

/-!
# Optimal clearance for upper bounds on two bond lengths

All four endpoints and all points of the two closed segments are
quantified. Inputs and the output are squared distances. The sharp
example uses perpendicular lines with an adjustable displacement.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

private theorem coords (a b : V) : ‖a-b‖^2 =
    (a 0-b 0)^2 + (a 1-b 1)^2 + (a ⟨2,by decide⟩-b ⟨2,by decide⟩)^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [Fin.sum_univ_succ]
  ring

theorem segment_example (x y z : ℝ) :
    ∃ a b c d : V, ‖a-b‖^2 = 4*x^2 ∧ ‖c-d‖^2 = 4*y^2 ∧
      ‖a-c‖^2 = x^2+y^2+z^2 ∧ ‖a-d‖^2 = x^2+y^2+z^2 ∧
      ‖b-c‖^2 = x^2+y^2+z^2 ∧ ‖b-d‖^2 = x^2+y^2+z^2 ∧
      ‖(a+(1/2:ℝ) • (b-a))-(c+(1/2:ℝ) • (d-c))‖^2 = z^2 := by
  refine ⟨!₂[x,0,0], !₂[-x,0,0], !₂[0,y,z], !₂[0,-y,z],?_⟩
  simp only [coords]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> simp <;> ring

def SegmentGuarantee (p q l r : ℝ) :=
  ∀ a b c d : V, ‖a-b‖^2 ≤ p → ‖c-d‖^2 ≤ q →
    l ≤ ‖a-c‖^2 → l ≤ ‖a-d‖^2 → l ≤ ‖b-c‖^2 → l ≤ ‖b-d‖^2 →
    ∀ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
    r ≤ ‖(a+s • (b-a))-(c+t • (d-c))‖^2

theorem segment_optimal {p q l r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    SegmentGuarantee p q l r ↔ r ≤ max 0 (l-(p+q)/4) := by
  let x := Real.sqrt (p/4)
  let y := Real.sqrt (q/4)
  let z := Real.sqrt (max 0 (l-(p+q)/4))
  have xx : x^2 = p/4 := Real.sq_sqrt (by positivity)
  have yy : y^2 = q/4 := Real.sq_sqrt (by positivity)
  have zz : z^2 = max 0 (l-(p+q)/4) := Real.sq_sqrt (le_max_left _ _)
  constructor
  · intro g
    obtain ⟨a,b,c,d,ab,cd,i,j,k,m,hit⟩ := segment_example x y z
    have bound : l ≤ x^2+y^2+z^2 := by
      linarith only [xx,yy,zz,le_max_right (0:ℝ) (l-(p+q)/4)]
    have half : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
    exact (g a b c d (by linarith only [ab,xx]) (by linarith only [cd,yy])
      (bound.trans_eq i.symm) (bound.trans_eq j.symm) (bound.trans_eq k.symm)
      (bound.trans_eq m.symm) _ _ half half).trans_eq (hit.trans zz)
  intro lim a b c d ab cd ac ad bc bd s t hs ht
  exact lim.trans (max_le (sq_nonneg _) (by
    linarith only [ab,cd,segment_clearance ac ad bc bd hs ht]))

assert_kernel_only segment_example
assert_kernel_only segment_optimal
end
end TetraStereo.Combinatorics.Universal.Packing
