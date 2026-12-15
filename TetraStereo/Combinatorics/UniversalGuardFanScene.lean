import TetraStereo.Combinatorics.UniversalGuardRational
import TetraStereo.Combinatorics.UniversalDesignSpatial

/-!
# The two five-site scenes in ring_fan_gap.py

Both scenes use the six bonds of K₂,₃. The two-parameter version
measures the base triangle. When AX is fixed at one, three local
bends at X can replace all three nonbonded measurements.
-/
namespace TetraStereo.Combinatorics.Universal.Guard.Cage
open HexagonStrip UniversalStereo Flip Flip.Fan
open scoped InnerProductSpace

def sites : List Site := [B,C,A,X,Y]

theorem sites_all : ∀ i, i ∈ sites := by
  rintro (i|i)
  · fin_cases i <;> simp [sites,B,C,A,X,Y]
  cases i <;> simp [sites,B,C,A,X,Y]

def rim (ax : Band) : List (Constraint Site) :=
  [.bond B X (.exactly 1),.bond C X (.exactly 1),
   .bond B Y (.exactly 1),.bond C Y (.exactly 1),
   .bond A X ax,.bond A Y (.above 0),
   .hand X C B A .positive,.hand Y C B A .negative,
   .bend X B Y (.above (-1/2))]

def both : List (Constraint Site) :=
  [.nonbond B C (.exactly 1),.nonbond B A (.exactly 1),.nonbond C A (.exactly 1)] ++
    rim (.above 0)

def single : List (Constraint Site) :=
  [.bend B X C (.exactly (1/2)),.bend B X A (.exactly (1/2)),
    .bend C X A (.exactly (1/2))] ++ rim (.exactly 1)

private theorem hand (p : Drawing) (j : Bool) :
    det (p C-p (.inr j)) (p B-p (.inr j)) (p A-p (.inr j)) = orient (p ∘ cell j) := by
  change _ = det (p C-p B) (p A-p B) (p (.inr j)-p B)
  simp only [det,PiLp.sub_apply]
  ring

private theorem angle {p : Drawing} (x : ‖p B-p X‖ = 1) (y : ‖p B-p Y‖ = 1) :
    Bend (.above (-1/2)) (p X-p B) (p Y-p B) ↔ -1/2 < cosB p := by
  rw [norm_sub_rev] at x y
  norm_num [Bend,x,y,cosB]

private theorem unit (v : V) : ‖v‖^2 = 1 ↔ ‖v‖ = 1 := by
  simpa using sq_eq_sq₀ (norm_nonneg v) (zero_le_one : (0:ℝ) ≤ 1)

theorem both_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Drawing) :
    (Realizes both p ∧ ‖p A-p X‖ = x ∧ ‖p A-p Y‖ = y) ↔
      Pair (x^2) (y^2) p ∧ -1/2 < cosB p := by
  simp only [Realizes,both,rim,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true,Constraint.Holds,Band.exactly_iff,Band.above_iff,
    Rat.cast_zero,Rat.cast_one,Sense.accepts]
  rw [show det (p C-p X) (p B-p X) (p A-p X) = _ from hand p true,
    show det (p C-p Y) (p B-p Y) (p A-p Y) = _ from hand p false]
  change _ ↔ (Function.Injective p ∧
    (‖p B-p C‖^2=1 ∧ ‖p B-p A‖^2=1 ∧ ‖p C-p A‖^2=1 ∧ ‖p B-p X‖^2=1 ∧
      ‖p C-p X‖^2=1 ∧ ‖p A-p X‖^2=x^2) ∧
    (‖p B-p C‖^2=1 ∧ ‖p B-p A‖^2=1 ∧ ‖p C-p A‖^2=1 ∧ ‖p B-p Y‖^2=1 ∧
      ‖p C-p Y‖^2=1 ∧ ‖p A-p Y‖^2=y^2) ∧ _ ∧ _) ∧ _
  simp only [unit,sq_eq_sq₀ (norm_nonneg _) hx.le,sq_eq_sq₀ (norm_nonneg _) hy.le]
  constructor
  · rintro ⟨⟨inj,⟨a,b,c⟩,u,v,s,t,_,_,h,k,e⟩,f,g⟩
    exact ⟨⟨inj,⟨a,b,c,u,v,f⟩,⟨a,b,c,s,t,g⟩,h,k⟩,(angle u s).mp e⟩
  rintro ⟨⟨inj,⟨a,b,c,u,v,f⟩,⟨_,_,_,s,t,g⟩,h,k⟩,e⟩
  exact ⟨⟨inj,⟨a,b,c⟩,u,v,s,t,hx.trans_eq f.symm,hy.trans_eq g.symm,h,k,
    (angle u s).mpr e⟩,f,g⟩

private theorem half {a b o : V} (x : ‖a-o‖ = 1) (y : ‖b-o‖ = 1) :
    Bend (.exactly (1/2)) (a-o) (b-o) ↔ ‖a-b‖ = 1 := by
  have e := norm_sub_sq_real (a-o) (b-o)
  rw [sub_sub_sub_cancel_right,x,y] at e
  norm_num [Bend,x,y]
  rw [← unit]
  constructor <;> intro h <;> linarith

theorem single_iff (p : Drawing) : Realizes single p ↔ Realizes both p ∧ ‖p A-p X‖ = 1 := by
  simp only [Realizes,single,both,rim,List.forall_mem_append,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true,Constraint.Holds,
    Band.exactly_iff,Band.above_iff,Rat.cast_zero,Rat.cast_one]
  constructor
  · rintro ⟨inj,⟨a,b,c⟩,u,v,s,t,f,rest⟩
    exact ⟨⟨inj,⟨(half u v).mp a,(half u f).mp b,(half v f).mp c⟩,u,v,s,t,
      zero_lt_one.trans_eq f.symm,rest⟩,f⟩
  rintro ⟨⟨inj,⟨a,b,c⟩,u,v,s,t,_,rest⟩,f⟩
  exact ⟨inj,⟨(half u v).mpr a,(half u f).mpr b,(half v f).mpr c⟩,u,v,s,t,f,rest⟩

theorem one_length {r : ℝ} (hr : 0 < r) :
    (∃ p, Realizes single p ∧ ‖p A-p Y‖ = r) ↔ r^2 < 3 ∧ r^2 ≠ 2 := by
  have e : (∃ p, Realizes single p ∧ ‖p A-p Y‖ = r) ↔ Admits (1^2) (r^2) := by
    simp only [single_iff,and_assoc,Admits,both_iff one_pos hr]
  rw [e,exact_iff]
  norm_num [Window,sq_pos_of_pos hr]
  intro _
  exact not_congr (by constructor <;> intro a <;> linarith)

def family : Design.Family (UniversalStereo.Coord Site) Bool Unit :=
  Design.spatial sites (fun _ => both)
    ((Design.lengthF A X false).and (Design.lengthF A Y true))

theorem compiled_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Design.possible family (fun b => if b then y else x) () ↔ Admits (x^2) (y^2) := by
  rw [family,Design.possible_iff _ _ _ sites_all,Admits]
  refine exists_congr fun p => ?_
  rw [Design.Pose,Formula.Holds,Design.lengthF_iff,Design.lengthF_iff]
  exact (and_congr_right' (and_congr eq_comm eq_comm)).trans (both_iff hx hy p)

def singleFamily : Design.Family (UniversalStereo.Coord Site) Unit Unit :=
  Design.spatial sites (fun _ => single) (Design.lengthF A Y ())

theorem compiled_single_iff {r : ℝ} (hr : 0 < r) :
    Design.possible singleFamily (fun _ => r) () ↔ r^2 < 3 ∧ r^2 ≠ 2 := by
  rw [singleFamily,Design.possible_iff _ _ _ sites_all,← one_length hr]
  refine exists_congr fun p => ?_
  rw [Design.Pose,Design.lengthF_iff,eq_comm]

assert_kernel_only sites_all
assert_kernel_only both_iff
assert_kernel_only single_iff
assert_kernel_only one_length
assert_kernel_only compiled_iff
assert_kernel_only compiled_single_iff
end TetraStereo.Combinatorics.Universal.Guard.Cage
