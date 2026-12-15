import TetraStereo.Combinatorics.UniversalPlaneSearch

/-!
# The residual requests after all binary restrictions have been imposed

Visible representatives are selected from the supplied label list.
An assignment outside this set cannot affect any remaining request.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
open Universal.Flip.Fan HexagonCage.Runtime Atlas
variable {I : Type} [DecidableEq I] (F : Frame I) (xs : List I)
  (cs : List (Constraint I)) (t : Parity.Rows I)

def visibleM := select xs fun j => forAny cs fun c =>
  forAny (support c) fun i =>
    (Parity.readM i t).localOp fun r => decide (0 < F.h i ∧ r.1 = j)

def sampleM (w : Word I) (i : I) : Meter Bool :=
  (Parity.readM i t).next fun z => (bitM w z.1).localOp (· ^^ z.2)

def testM (w : Word I) :=
  forAll cs fun c =>
    (emit (support c) fun i => (sampleM t w i).localOp (fun b => (i,b))).localOp
      fun a => F.accepts (bits a) c

def solveRestM :=
  (F.visibleM xs cs t).next fun keys => branchM (F.testM cs t) keys []

theorem visibleM_mem (full : ∀ i, i ∈ xs) {c : Constraint I} (hc : c ∈ cs)
    {i : I} (hi : i ∈ support c) (pos : 0 < F.h i) :
    (Parity.readM i t).out.1 ∈ (F.visibleM xs cs t).out := by
  simp only [visibleM,select,forAny,Meter.localOp,List.mem_filter,List.any_eq_true,
    decide_eq_true_eq]
  exact ⟨full _,c,hc,i,hi,pos,rfl⟩

theorem testM_iff (w : Word I) :
    (F.testM cs t w).out = true ↔
      ∀ c ∈ cs, c.Holds (F.pose (Parity.paint t (bits w))) := by
  simp only [testM,forAll,Meter.localOp,emit,List.all_eq_true]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro _
  rw [← accepts_iff]
  apply iff_of_eq; apply congrArg (· = true)
  exact F.accepts_local _ c (cached (support c) (Parity.paint t (bits w)))

theorem solveRestM_iff (full : ∀ i, i ∈ xs) :
    (F.solveRestM xs cs t).out = true ↔
    ∃ g, ∀ c ∈ cs, c.Holds (F.pose (Parity.paint t g)) := by
  simp only [solveRestM,Meter.next,branchM_spec,List.append_nil,testM_iff]
  constructor
  · rintro ⟨w,_,ok⟩
    exact ⟨_,ok⟩
  rintro ⟨g,ok⟩
  let ks := (F.visibleM xs cs t).out.reverse
  let w := ks.map fun i => (i,g i)
  refine ⟨w,by simp [w,ks,List.map_map,Function.comp_def],?_⟩
  intro c hc
  apply (holds_on_support (p := F.pose (Parity.paint t g)) ?_).mp (ok c hc)
  intro i hi
  by_cases pos : 0 < F.h i
  · have mem : (Parity.readM i t).out.1 ∈ ks :=
      List.mem_reverse.mpr (F.visibleM_mem xs cs t full hc hi pos)
    simp only [pose,Parity.paint,Parity.value,w,cached ks g _ mem]
  have a : (F.h i:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt pos)
  simp [pose,Real.sqrt_eq_zero_of_nonpos a]

assert_kernel_only testM_iff
assert_kernel_only solveRestM_iff
end TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
