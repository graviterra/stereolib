import TetraStereo.Combinatorics.UniversalFlipSidePaths
import TetraStereo.Combinatorics.UniversalFlipRadiusSpoke

/-!
# One realization simultaneously maximizes all distances from site zero

The contact conditions are lower bounds measured from one common
site. In ordinary side lengths the allowed vectors are cut out by
two linear inequalities per spoke, including the zero spoke.
-/
namespace TetraStereo.Combinatorics.Universal.Flip.Cone
open HexagonStrip Set
noncomputable section
variable {n : ℕ} {p : Fin (n+3) → V} {d : Fin (n+3) → ℝ}

def Far (d : Fin (n+3) → ℝ) (p : Fin (n+3) → V) :=
  ∀ i, d i ≤ ‖p 0 - p i‖

def ArcFloor (d l : Fin (n+3) → ℝ) := ∀ i, d i ≤ radius l i.val

theorem layout_radius (l : Sides n) (i : Fin (n+3)) :
    ‖layout l 0 - layout l i‖ = radius l.val i.val := by
  have origin : layout l 0 = 0 := rfl
  rw [origin,zero_sub,norm_neg]
  by_cases first : i.val = 0
  · rw [layout,if_pos first,first,norm_zero,radius_eq_min]
    have h : 0 ≤ returnArc l.val 0 :=
      Finset.sum_nonneg fun j _ => (l.property j).1.le
    simp [forwardArc,min_eq_left h]
  rw [layout,if_neg first,(rays_spec _ _ (by omega)).2,Nat.sub_add_cancel (by omega)]

theorem far_layout (l : Sides n) : Far d (layout l) ↔ ArcFloor d l.val := by
  simp only [Far,ArcFloor,layout_radius]

theorem Far.arcs (h : Far d p) : ArcFloor d (sides p) :=
  fun i => (h i).trans (spoke_le_radius p i)

theorem ArcFloor.mono {l h : Fin (n+3) → ℝ} (a : ArcFloor d l) (le : l ≤ h) :
    ArcFloor d h := by
  intro i
  obtain ⟨x,y⟩ := (le_radius_iff _ _ _).mp (a i)
  exact (le_radius_iff _ _ _).mpr ⟨x.trans (Finset.sum_le_sum fun j _ => le j),
    y.trans (Finset.sum_le_sum fun j _ => le j)⟩

private theorem linear_sum (s : Finset (Fin (n+3))) (x y : Fin (n+3) → ℝ) (a b : ℝ) :
    ∑ i ∈ s, (a • x + b • y) i = a*(∑ i ∈ s, x i) + b*(∑ i ∈ s, y i) := by
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_add_distrib]

theorem arc_convex (d : Fin (n+3) → ℝ) : Convex ℝ {l | ArcFloor d l} := by
  intro x hx y hy a b ha hb sum i
  have combo {u v : ℝ} (hu : d i ≤ u) (hv : d i ≤ v) : d i ≤ a*u + b*v := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    rwa [← add_mul,sum,one_mul] at h
  obtain ⟨xl,xr⟩ := (le_radius_iff _ _ _).mp (hx i)
  obtain ⟨yl,yr⟩ := (le_radius_iff _ _ _).mp (hy i)
  rw [le_radius_iff,forwardArc,returnArc,linear_sum,linear_sum]
  exact ⟨combo xl yl,combo xr yr⟩

theorem sides_convex (n : ℕ) : Convex ℝ {l : Fin (n+3) → ℝ | Admissible l} := by
  intro x hx y hy a b ha hb sum i
  have pos : 0 < a*x i + b*y i := by
    rcases ha.eq_or_lt with e|e
    · rw [← e,zero_add] at sum
      simpa [← e,sum] using (hy i).1
    exact add_pos_of_pos_of_nonneg (mul_pos e (hx i).1) (mul_nonneg hb (hy i).1.le)
  refine ⟨pos,?_⟩
  rw [linear_sum,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hx i).2 ha,mul_le_mul_of_nonneg_left (hy i).2 hb]

theorem fixed_far_along (l d : Fin (n+3) → ℝ) :
    Along (cycle n) {z | sides z = l ∧ Far d z} := by
  rintro x ⟨cx,fx⟩ y ⟨cy,fy⟩ t z hz
  have sqs (p : Fin (n+3) → V) (i) : edges p i = sides p i ^ 2 := rfl
  let r (i) := l i ^ 2
  have xx : edges x ∈ ({r} : Set (Fin (n+3) → ℝ)) := by
    exact funext fun i => by rw [sqs,cx]
  have yy : edges y ∈ ({r} : Set (Fin (n+3) → ℝ)) := by
    exact funext fun i => by rw [sqs,cy]
  have zz : edges z = r := along_edges (convex_singleton _) x xx y yy t z hz
  constructor
  · funext i
    have pos : 0 ≤ l i := by rw [← cx]; exact norm_nonneg _
    exact (sq_eq_sq₀ (norm_nonneg _) pos).mp (congrFun zz i)
  intro i
  obtain ⟨e,he,j,_,a,_⟩ := cycle_edges n i
  have root : e 0 = 0 := by
    obtain ⟨_,_,rfl⟩ := (mem_cycle_iff n e).mp he
    rfl
  have h := congrFun (congrFun (hz e he) 0) j
  simp only [blend,dist,root,a] at h
  by_cases neg : d i ≤ 0
  · exact neg.trans (norm_nonneg _)
  have pos := le_of_not_ge neg
  apply (sq_le_sq₀ pos (norm_nonneg _)).mp
  rw [h]
  have le := add_le_add
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ pos (norm_nonneg _)).mpr (fx i))
      (sub_nonneg.mpr t.property.2))
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ pos (norm_nonneg _)).mpr (fy i)) t.property.1)
  rwa [← add_mul,sub_add_cancel,one_mul] at le

assert_kernel_only layout_radius
assert_kernel_only far_layout
assert_kernel_only Far.arcs
assert_kernel_only arc_convex
assert_kernel_only sides_convex
assert_kernel_only fixed_far_along
end
end TetraStereo.Combinatorics.Universal.Flip.Cone
