import TetraStereo.Combinatorics.HexagonCageScreen
import TetraStereo.Combinatorics.HexagonFrameFind

/-!
# Search starting with adjacency data

A negative answer certifies impossibility, even without a cover.
An absent answer reports that the propagation method does not apply.
An atom list may repeat names. Only the completeness statements for
cover discovery require it to contain all vertices.
-/

namespace TetraStereo.Combinatorics.HexagonCage
open HexagonStrip

variable {I : Type}

def Realizes (G : I → I → Prop) (hands : List (Hand I)) (saturated : Bool) : Prop :=
  ∃ p : I → V, Model G hands p ∧ (saturated = true → Capped G p)

variable [Fintype I] [DecidableEq I] (G : I → I → Prop) [DecidableRel G]

instance girthDecidable : Decidable (Girth G) :=
  decidable_of_iff ((∀ i, ¬ G i i) ∧
    ∀ x a u c, G x a → G a u → G u c → x ≠ u → a ≠ c →
      x ≠ c ∧ ¬ G x c ∧ ∀ y, G y x → ¬ G y c)
    ⟨fun h => ⟨h.1,fun {x a u c} ha hb hc hn hk =>
      ⟨(h.2 x a u c ha hb hc hn hk).1,(h.2 x a u c ha hb hc hn hk).2.1,
        fun {y} => (h.2 x a u c ha hb hc hn hk).2.2 y⟩⟩,
      fun h => ⟨h.loop,fun _ _ _ _ ha hb hc hn hk =>
        ⟨(h.path ha hb hc hn hk).1,(h.path ha hb hc hn hk).2.1,
          fun _ => (h.path ha hb hc hn hk).2.2⟩⟩⟩

def run (atoms : List I) (hands : List (Hand I)) (saturated : Bool) : Option Bool :=
  match findCover G atoms with
  | none => if Girth G then none else some false
  | some t => some (if saturated then solveCapped G t hands else solve G t hands)

variable {G} {atoms : List I} {hands : List (Hand I)} {saturated b : Bool}

theorem run_correct (hs : ∀ {i j}, G i j → G j i)
    (hr : run G atoms hands saturated = some b) :
    b = true ↔ Realizes G hands saturated := by
  unfold run at hr
  cases h : findCover G atoms with
  | none =>
    rw [h] at hr
    simp only at hr
    split at hr
    · contradiction
    next hg =>
      cases hr
      exact ⟨fun e => by contradiction,fun ⟨_,m,_⟩ => (hg (m.girth hs)).elim⟩
  | some t =>
    have c := findCover_sound hs h
    rw [h] at hr
    cases saturated <;> cases hr
    · simpa [Realizes] using (solve_iff (hands := hands) c)
    simpa [Realizes] using (solveCapped_iff (hands := hands) c)

theorem outside_iff (hs : ∀ {i j}, G i j → G j i) (all : ∀ i, i ∈ atoms) :
    run G atoms hands saturated = none ↔ Girth G ∧ ¬ ∃ t, Cover G t := by
  rw [← findCover_none hs all]
  unfold run
  cases findCover G atoms <;> simp

theorem run_total_of_cover (hs : ∀ {i j}, G i j → G j i) (all : ∀ i, i ∈ atoms)
    {t : Plan I} (c : Cover G t) :
    ∃ yes, run G atoms hands saturated = some yes ∧
      (yes = true ↔ Realizes G hands saturated) := by
  cases h : run G atoms hands saturated with
  | none => exact (((outside_iff hs all).mp h).2 ⟨t,c⟩).elim
  | some b => exact ⟨b,rfl,run_correct hs h⟩

assert_kernel_only run_correct
assert_kernel_only outside_iff
assert_kernel_only run_total_of_cover

end TetraStereo.Combinatorics.HexagonCage
