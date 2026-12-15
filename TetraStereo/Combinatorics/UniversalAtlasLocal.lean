import TetraStereo.Combinatorics.UniversalAtlasMenger
import TetraStereo.Combinatorics.UniversalAtlasSense

/-!
# How many labels must agree at a time?

Assume the squared distances are shared, including every pair between
different constraint supports. Six labels suffice for the metric.
Handed constraints need a connected graph of comparisons, where two
hands can be compared if both supports fit inside the tested size.
Connectivity is expressed by constancy of every locally constant
predicate. It is vacuous for zero or one hand.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip
variable {I : Type} {xs : List I} {D : I → I → ℝ} {cs : List (Constraint I)} {n : ℕ}

def Together (n : ℕ) (c d : Constraint I) :=
  ∃ ys : List I, ys.length ≤ n ∧ support c ⊆ ys ∧ support d ⊆ ys

def Linked (cs : List (Constraint I)) (n : ℕ) :=
  ∀ f : Constraint I → Prop,
    (∀ c ∈ cs, ¬ IsMetric c → ∀ d ∈ cs, ¬ IsMetric d → Together n c d → (f c ↔ f d)) →
    ∀ c ∈ cs, ¬ IsMetric c → ∀ d ∈ cs, ¬ IsMetric d → (f c ↔ f d)

theorem linked_eight (cs : List (Constraint I)) : Linked cs 8 := by
  intro f localEq c hc nc d hd nd
  apply localEq c hc nc d hd nd
  refine ⟨support c ++ support d,?_,fun _ h => List.mem_append_left _ h,
    fun _ h => List.mem_append_right _ h⟩
  rw [List.length_append]
  exact Nat.add_le_add (support_length c) (support_length d)

theorem linked_metric (h : ∀ c ∈ cs, IsMetric c) (n : ℕ) : Linked cs n :=
  fun _ _ c hc nc => (nc (h c hc)).elim

variable {p : I → V}

theorem AtMost.one (h : AtMost D cs n) (size : 4 ≤ n)
    (eq : ∀ i j, ‖p i-p j‖^2 = D i j) (c) (hc : c ∈ cs) :
    c.Holds p ∨ c.Holds (-p) := by
  obtain ⟨q,t,_,ok⟩ := h (support c) ((support_length c).trans size)
  have same : ∀ i ∈ support c, ∀ j ∈ support c, ‖q i-q j‖^2 = ‖p i-p j‖^2 :=
    fun i hi j hj => (t i hi j hj).trans (eq i j).symm
  have sub : support c ⊆ support c := fun _ h => h
  rcases transport same with direct|rev
  · exact .inl ((direct c sub).mp (ok c hc sub))
  exact .inr ((rev c sub).mp (ok c hc sub))

theorem AtMost.agree (h : AtMost D cs n)
    (eq : ∀ i j, ‖p i-p j‖^2 = D i j)
    (c) (hc : c ∈ cs) (nc : ¬ IsMetric c) (d) (hd : d ∈ cs) (nd : ¬ IsMetric d)
    (near : Together n c d) : c.Holds p ↔ d.Holds p := by
  obtain ⟨ys,len,sc,sd⟩ := near
  obtain ⟨q,t,_,ok⟩ := h ys len
  have same : ∀ i ∈ ys, ∀ j ∈ ys, ‖q i-q j‖^2 = ‖p i-p j‖^2 :=
    fun i hi j hj => (t i hi j hj).trans (eq i j).symm
  rcases transport same with direct|rev
  · exact iff_of_true ((direct c sc).mp (ok c hc sc)) ((direct d sd).mp (ok d hd sd))
  exact iff_of_false (fun a => exclusive nc a ((rev c sc).mp (ok c hc sc)))
    (fun a => exclusive nd a ((rev d sd).mp (ok d hd sd)))

theorem local_global (full : ∀ i, i ∈ xs) (size : 6 ≤ n)
    (linked : Linked cs n) (h : AtMost D cs n) : Global D cs := by
  obtain ⟨q,eq,inj⟩ := menger full h size
  have one := h.one (by omega) eq
  by_cases all : ∀ c ∈ cs, c.Holds q
  · exact ⟨q,eq,inj,all⟩
  push Not at all
  obtain ⟨c,hc,bad⟩ := all
  have nc : ¬ IsMetric c := fun m => bad ((metric_neg m q).mp ((one c hc).resolve_left bad))
  have same := linked (fun a => a.Holds q) (h.agree eq) c hc nc
  refine ⟨-q,fun i j => (neg_distance q i j).trans (eq i j),
    fun i j e => inj (neg_injective e),fun d hd => ?_⟩
  rcases one d hd with ok|ok
  · by_cases m : IsMetric d
    · exact (metric_neg m q).mpr ok
    exact (bad ((same d hd m).mpr ok)).elim
  exact ok

theorem eight_iff (full : ∀ i, i ∈ xs) : Global D cs ↔ AtMost D cs 8 :=
  ⟨fun g ys _ => g.on ys,local_global full (by decide) (linked_eight cs)⟩

theorem six_iff (full : ∀ i, i ∈ xs) (h : Linked cs 6) :
    Global D cs ↔ AtMost D cs 6 :=
  ⟨fun g ys _ => g.on ys,local_global full le_rfl h⟩

theorem completion_iff [DecidableEq I] (full : ∀ i, i ∈ xs) :
    (compile xs cs).Sat ↔ ∃ D, AtMost D cs 8 := by
  rw [existence_iff _ _ full]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨_,(eight_iff full).mp ⟨p,fun _ _ => rfl,h⟩⟩
  rintro ⟨D,h⟩
  obtain ⟨p,_,ok⟩ := (eight_iff full).mpr h
  exact ⟨p,ok⟩

assert_kernel_only linked_eight
assert_kernel_only linked_metric
assert_kernel_only local_global
assert_kernel_only eight_iff
assert_kernel_only six_iff
assert_kernel_only completion_iff
end TetraStereo.Combinatorics.UniversalStereo.Atlas
