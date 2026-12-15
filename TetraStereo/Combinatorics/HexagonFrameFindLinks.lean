import TetraStereo.Combinatorics.HexagonFrameDecide

/-!
# Enumerating every legal link of two six-rings

Extend walks along edges only. The maximum depth is fixed independently
of the graph size. The label list may contain repetitions. With complete
labels the result contains exactly the legal links.
-/

namespace TetraStereo.Combinatorics.HexagonCage
variable {I : Type}
variable (G : I → I → Prop) [DecidableRel G] (atoms : List I)

def neighbours (x : I) : List I := atoms.filter (fun j => decide (G x j))

def walkSix : List (Ring I) :=
  atoms.flatMap fun x =>
    (neighbours G atoms x).flatMap fun a =>
    (neighbours G atoms a).flatMap fun u =>
    (neighbours G atoms u).flatMap fun c =>
    (neighbours G atoms c).flatMap fun z =>
    (neighbours G atoms z).map fun b => ⟨x,a,u,c,z,b⟩

def walkFrom (r : Ring I) : List (Link I) :=
  ((neighbours G atoms r.a).flatMap fun w =>
    (neighbours G atoms w).flatMap fun d =>
    (neighbours G atoms d).map fun y => Link.two r w d y) ++
  ((neighbours G atoms r.c).flatMap fun y =>
    (neighbours G atoms y).map fun w => Link.three r w y)

def legalLinks [DecidableEq I] : List (Link I) :=
  ((walkSix G atoms).filter (fun r => decide (Cycle G r)) |>.flatMap (walkFrom G atoms)).filter
    (fun l => decide (Legal G l))

variable {G atoms}

theorem mem_neighbours (all : ∀ i, i ∈ atoms) {i j : I} (e : G i j) :
    j ∈ neighbours G atoms i :=
  List.mem_filter.mpr ⟨all j, decide_eq_true e⟩

theorem Cycle.in_walk (all : ∀ i, i ∈ atoms) {r : Ring I} (h : Cycle G r) :
    r ∈ walkSix G atoms := by
  simp only [walkSix,List.mem_flatMap,List.mem_map]
  exact ⟨r.x,all _,r.a,mem_neighbours all h.xa,r.u,mem_neighbours all h.au,
    r.c,mem_neighbours all h.uc,r.z,mem_neighbours all h.cz,r.b,mem_neighbours all h.zb,rfl⟩

theorem Legal.in_walk (all : ∀ i, i ∈ atoms) {l : Link I} (h : Legal G l) :
    l ∈ walkFrom G atoms l.src := by
  have d := h.2.1
  cases l with
  | two r w d' y =>
    apply List.mem_append_left
    simp only [List.mem_flatMap,List.mem_map]
    exact ⟨w,mem_neighbours all d.au,d',mem_neighbours all d.uc,y,mem_neighbours all d.cz,rfl⟩
  | three r w y =>
    apply List.mem_append_right
    simp only [List.mem_flatMap,List.mem_map]
    exact ⟨y,mem_neighbours all d.cz,w,mem_neighbours all d.zb,rfl⟩

variable [DecidableEq I]

theorem legalLinks_sound {l : Link I} (h : l ∈ legalLinks G atoms) : Legal G l :=
  of_decide_eq_true (List.mem_filter.mp h).2

theorem legalLinks_complete (all : ∀ i, i ∈ atoms) {l : Link I} (h : Legal G l) :
    l ∈ legalLinks G atoms :=
  List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨l.src,
    List.mem_filter.mpr ⟨h.1.in_walk all, decide_eq_true h.1⟩, h.in_walk all⟩,
    decide_eq_true h⟩

assert_kernel_only legalLinks_sound
assert_kernel_only legalLinks_complete

end TetraStereo.Combinatorics.HexagonCage
