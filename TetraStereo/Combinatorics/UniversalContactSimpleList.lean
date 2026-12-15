import TetraStereo.Combinatorics.UniversalContactSimple
import TetraStereo.Combinatorics.UniversalContactSampling

/-!
# Contact events indexed by the actual list

The index type may be infinite, or it may contain unused labels.
Only members of the given list generate events. Repeated entries cost
time on the metered traversal but have no logical effect.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open Set HexagonCage.Runtime

variable {J E : Type} {k : J → ℝ} {i j : E → J} {lo hi : E → ℝ}
  {l L M : ℝ}

theorem simple_events_list [Nonempty J] (es : List E) (peak : Peak k M) (hl : 0 < l)
    (hk : ∀ x, 0 < k x) :
    (∃ p ∈ System l L k (Contacts es i j lo hi), Function.Injective p) ↔
      ∃ s, Candidate l (min L (4-M)) (fun e : {e // e ∈ es} => k (i e.val))
        (fun e => k (j e.val)) (fun e => lo e.val) (fun e => hi e.val) s ∧
        s ∈ Icc l (min L (4-M)) ∧
        ∃ b, FitsBands es i j lo hi (4-M) k b s ∧ DistinctMarks s k b := by
  letI : Finite {e // e ∈ es} := es.finite_toSet
  simpa only [EventAt,Function.comp_def,Contacts,FitsBands,List.mem_attach,
    forall_true_left,Subtype.forall] using
    simple_events (L := L) (es := es.attach) (i := fun e => i e.val) (j := fun e => j e.val)
      (lo := fun e => lo e.val) (hi := fun e => hi e.val) peak hl hk (List.mem_attach es)

theorem sampleM_list_iff (es : List E) (l H : ℚ) (a b lo hi : E → ℚ)
    (test : ℚ → Meter Bool) :
    (sampleM es l H a b lo hi test).out = true ↔
      ∃ s : ℚ, Candidate l H (fun e : {e // e ∈ es} => a e.val)
        (fun e => b e.val) (fun e => lo e.val) (fun e => hi e.val) s ∧
        (test s).out = true := by
  simpa only [sampleM,forAny,Meter.or,Meter.both,Bool.or_eq_true,List.any_eq_true,
    List.mem_attach,true_and,Subtype.exists,exists_prop] using
    sampleM_iff es.attach l H (fun e => a e.val) (fun e => b e.val) (fun e => lo e.val)
      (fun e => hi e.val) test (List.mem_attach es)

assert_kernel_only simple_events_list
assert_kernel_only sampleM_list_iff

end TetraStereo.Combinatorics.Universal.Flip.Fan
