import TetraStereo.Combinatorics.UniversalPathMotion
import TetraStereo.Combinatorics.UniversalPathCrossing

/-! # A crossing-free ideal hydrogen completion for an arbitrary realization

Quantifying over all ideal directions is equivalent to testing the two
arms. Their order may change independently at every site. -/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Cycle
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

open Atlas.Height

def Arm (p : Label → V) (i : Label) (w : V) :=
  Ideal (p (i+1)-p i) (p (i-1)-p i) w

def Admits (p : Label → V) (r : ℝ) :=
  (∀ i j : Label, i ≠ j → i ≠ j+1 → i+1 ≠ j → Separated (p i) (p (i+1)) (p j) (p (j+1))) ∧
  (∀ i j w, Arm p i w → i ≠ j → i ≠ j+1 →
    Separated (p i) (p i+r • w) (p j) (p (j+1))) ∧
  (∀ i j w v, Arm p i w → Arm p j v → i ≠ j →
    Separated (p i) (p i+r • w) (p j) (p j+r • v))

variable {r : ℝ} {p q : Label → V}

theorem canonical (f : Bool) : Admits (point f) r ↔ Clear f r := by
  have ok (i e) : Arm (point f) i (dir f i e) := ray_ideal (neighbors f i) e
  constructor
  · exact fun g => ⟨g.1,fun i j e => g.2.1 i j _ (ok i e),
      fun i j e d => g.2.2 i j _ _ (ok i e) (ok j d)⟩
  intro g
  refine ⟨g.1,?_,?_⟩
  · intro i j w hw
    obtain ⟨e,rfl⟩ := ray_only (neighbors f i) hw
    exact g.2.1 i j e
  intro i j w v hw hv
  obtain ⟨e,rfl⟩ := ray_only (neighbors f i) hw
  obtain ⟨d,rfl⟩ := ray_only (neighbors f j) hv
  exact g.2.2 i j e d

theorem Admits.back (same : table p = table q) (ok : Admits q r) : Admits p r := by
  obtain ⟨R,b,e⟩ := affine_of_sq (p := p) (q := q) (fun i j => congrFun (congrFun same i) j)
  have move (i w) (hw : Arm p i w) : Arm q i (R w) := by
    unfold Arm Ideal
    simp only [← e,add_sub_add_right_eq_sub,← map_sub,LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.norm_map]
    exact hw
  have seg (a c : V) (t : ℝ) :
      R a+b + t • (R c+b-(R a+b)) = R (a+t • (c-a))+b := by
    rw [add_sub_add_right_eq_sub,← map_sub,← map_smul,add_right_comm,map_add]
  have pull (a c d g : V)
      (s : Separated (R a+b) (R c+b) (R d+b) (R g+b)) : Separated a c d g := by
    intro t u ht hu eq
    apply s t u ht hu
    rw [seg,seg,eq]
  refine ⟨?_,?_,?_⟩
  · intro i j h k l
    apply pull
    simpa only [e] using ok.1 i j h k l
  · intro i j w hw h k
    apply pull
    rw [map_add,map_smul,add_right_comm (R (p i)),e,e,e]
    exact ok.2.1 i j _ (move _ _ hw) h k
  intro i j w v hw hv h
  apply pull
  rw [map_add,map_add,map_smul,map_smul,add_right_comm (R (p i)),add_right_comm (R (p j)),e,e]
  exact ok.2.2 i j _ _ (move _ _ hw) (move _ _ hv) h

theorem selection (hr : r ∈ Set.Ioc (0:ℝ) (4/5)) (read : Reads p) :
    Admits p r ↔ table (point true) = table p ∨ r < threshold := by
  rcases full_iff.mp read with same|same
  · have ne : table (point true) ≠ table p := by
      rw [← same]
      exact fun eq => changed.ne (congrFun (congrFun eq.symm 0) 4)
    rw [show Admits p r ↔ Admits (point false) r from
      ⟨Admits.back same,Admits.back same.symm⟩,canonical,clear_iff _ hr]
    simp [ne]
  have a : Admits (point true) r := (canonical _).mpr ((clear_iff _ hr).mpr (.inl rfl))
  exact ⟨fun _ => .inl same,fun _ => a.back same.symm⟩

theorem example_ratio (read : Reads p) :
    Admits p (109/154) ↔ table (point true) = table p := by
  rw [selection (by norm_num : (109/154:ℝ) ∈ Set.Ioc (0:ℝ) (4/5)) read,
    or_iff_left (not_lt.mpr bounds.2.le)]

assert_kernel_only canonical
assert_kernel_only selection
assert_kernel_only example_ratio

end
end TetraStereo.Combinatorics.UniversalStereo.Path.Cycle
