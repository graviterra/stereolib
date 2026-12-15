import TetraStereo.Combinatorics.UniversalPlaneData
import TetraStereo.Combinatorics.UniversalAtlasAvailable

/-!
# Finding a noncollinear triangle among fully observed rows

Only the labels with complete rows enter the cubic search. All three
indices are tried in input order. We charge the full scan even if
a success permits skipping later candidates.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane
open Atlas HexagonCage.Runtime

variable {I A : Type}

def seekM (f : I → Meter (Option A)) : List I → Meter (Option A)
  | [] => unitOp none
  | i::xs => (f i).both (seekM f xs) fun r s => r.or s

theorem seekM_hit {f : I → Meter (Option A)} {xs : List I} {a : A}
    (h : (seekM f xs).out = some a) : ∃ i ∈ xs, (f i).out = some a := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    simp only [seekM,Meter.both] at h
    cases e : (f i).out with
    | none =>
      rw [e] at h
      obtain ⟨j,hj,eq⟩ := ih h
      exact ⟨j,List.mem_cons_of_mem _ hj,eq⟩
    | some b =>
      rw [e] at h
      exact ⟨i,List.mem_cons_self,e.trans h⟩

theorem seekM_empty (f : I → Meter (Option A)) (xs : List I) :
    (seekM f xs).out = none ↔ ∀ i ∈ xs, (f i).out = none := by
  induction xs with
  | nil => simp [seekM,unitOp]
  | cons i xs ih =>
    simp only [seekM,Meter.both,List.forall_mem_cons]
    cases (f i).out <;> simp [Option.or,ih]

theorem seekM_steps {f : I → Meter (Option A)} {xs : List I} {k n : ℕ}
    (len : xs.length ≤ n) (h : ∀ i, (f i).steps ≤ k) : (seekM f xs).steps ≤ loop n k := by
  apply le_trans _ (loop_mono len le_rfl)
  clear len
  induction xs with
  | nil => simp [seekM,unitOp,loop]
  | cons i xs ih =>
    have a := h i
    simp only [seekM,Meter.both,loop,List.length_cons,Nat.succ_mul] at ih ⊢
    omega

variable (xs : List I) (O : Observations I)

def completeM := select xs fun i => forAll xs fun j => unitOp (O i j).isSome

def tryM (a b c : I) : Meter (Option (Frame I)) :=
  let F : Frame I := ⟨zeroFill O,a,b,c⟩
  unitOp (if 0 < F.u ∧ 0 < F.w then some F else none)

def chooseM :=
  (completeM xs O).next fun ys =>
    seekM (fun a => seekM (fun b => seekM (tryM O a b) ys) ys) ys

def Ready (F : Frame I) :=
  0 < F.u ∧ 0 < F.w ∧ ∀ j ∈ [F.a,F.b,F.c], ∀ i, O j i = some (F.D j i)

def HasTriangle :=
  ∃ a b c, let F : Frame I := ⟨zeroFill O,a,b,c⟩
           0 < F.u ∧ 0 < F.w ∧ ∀ j ∈ [a,b,c], ∀ i, (O j i).isSome = true

theorem completeM_mem (full : ∀ i, i ∈ xs) (i : I) :
    i ∈ (completeM xs O).out ↔ ∀ j, (O i j).isSome = true := by
  simp only [completeM,select,forAll,unitOp,List.mem_filter,List.all_eq_true,full,true_and,
    forall_const]

theorem chooseM_hit (full : ∀ i, i ∈ xs) {F : Frame I}
    (h : (chooseM xs O).out = some F) : Ready O F := by
  simp only [chooseM,Meter.next] at h
  obtain ⟨a,ha,h⟩ := seekM_hit h
  obtain ⟨b,hb,h⟩ := seekM_hit h
  obtain ⟨c,hc,h⟩ := seekM_hit h
  simp only [tryM,unitOp] at h
  split at h
  next good =>
    obtain rfl := Option.some.inj h
    refine ⟨good.1,good.2,fun j hj i => ?_⟩
    have mem : j ∈ (completeM xs O).out := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl <;> assumption
    obtain ⟨d,e⟩ := Option.isSome_iff_exists.mp ((completeM_mem xs O full j).mp mem i)
    simp [zeroFill,e]
  contradiction

theorem chooseM_none (full : ∀ i, i ∈ xs) :
    (chooseM xs O).out = none ↔ ¬ HasTriangle O := by
  simp only [chooseM,Meter.next,seekM_empty,completeM_mem xs O full,tryM,unitOp,
    ite_eq_right_iff,reduceCtorEq,imp_false,HasTriangle,
    List.forall_mem_cons,List.not_mem_nil,false_implies]
  grind

def chooseCost (n : ℕ) := loop n (loop n 1) + loop n (loop n (loop n 1)) + 1

theorem chooseM_steps : (chooseM xs O).steps ≤ chooseCost xs.length := by
  have a : (completeM xs O).out.length ≤ xs.length := List.length_filter_le ..
  have b : (completeM xs O).steps = loop xs.length (loop xs.length 1) := by
    simp only [completeM,select,forAll,unitOp,cells_const]
  simp only [chooseM,Meter.next,chooseCost,b]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  apply seekM_steps a
  intro x
  apply seekM_steps a
  intro y
  exact seekM_steps a (fun _ => le_rfl)

assert_kernel_only chooseM_hit
assert_kernel_only chooseM_none
assert_kernel_only chooseM_steps
end TetraStereo.Combinatorics.UniversalStereo.Plane
