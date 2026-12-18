import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchBound

/-! # An orthogonal isolated axis drops out of a prefix law -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {u v : Rays} {A B T : Mask} {i j : Site}

theorem mark_flip (v : Dir) : mark (flip v) = 1 - S v := by
  have e : S (flip v) = -S v := by
    ext i j
    all_goals cases i <;> cases j <;> simp [S,flip] <;> ring
  rw [mark,e,sub_eq_add_neg]

theorem reflection (h : i ∉ A) (d : ∀ j ∈ A, inner (u i) (u j) = 0) :
    probe u (insert i A) = probe u A := by
  let v := Function.update u i (flip (u i))
  let w := mark ∘ Batch.restrict u A
  have same : Batch.Same (Batch.restrict u (insert i A)) (Batch.restrict v (insert i A)) := by
    intro j k
    by_cases a : j = i
    · subst j
      by_cases b : k = i
      · subst k; simp [Batch.restrict,v]
      by_cases c : k ∈ A
      · simp [Batch.restrict,v,b,c,d k c]
      simp [Batch.restrict,v,b,c,inner,nil]
    by_cases b : k = i
    · subst k
      by_cases c : j ∈ A
      · simp [Batch.restrict,v,a,c,Batch.symm (u j) (u i),d j c]
      simp [Batch.restrict,v,a,c,inner,nil]
    simp [Batch.restrict,v,a,b]
  have e : mark ∘ Batch.restrict u (insert i A) = Function.update w i (mark (u i)) := by
    funext j
    by_cases t : j = i
    · subst j; simp [Batch.restrict]
    simp [t,w,Batch.restrict]
  have f : mark ∘ Batch.restrict v (insert i A) = Function.update w i (mark (flip (u i))) := by
    funext j
    by_cases t : j = i
    · subst j; simp [Batch.restrict,v]
    simp [t,w,Batch.restrict,v]
  have z : Function.update w i 1 = w := by
    have t : w i = 1 := by simp [w,Batch.restrict,h,mark_nil]
    rw [←t,Function.update_eq_self]
  have g := D_same same
  rw [e,f,mark_flip,single_diff,z] at g
  have t : D (Function.update w i (mark (u i))) =
      D w + D (Function.update w i (S (u i))) := by
    have p := D_linear w i 1 (S (u i)) 1 1
    simpa only [one_smul,one_mul,z,mark] using p
  rw [restrict_mark,restrict_mark,e]
  change _ = D w
  linarith only [g,t]

assert_kernel_only reflection

end
end TetraStereo.Clar.Affinity.Route
