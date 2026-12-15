import TetraStereo.Combinatorics.UniversalCensus

/-!
# Kernel replay of the exact word law

The finite computation uses membership of rational offsets. Its answer
agrees for every input with solving for one common *real* cap depth.
-/
namespace TetraStereo.Combinatorics.Universal.Overlap
open Replay

def two (l m : List ℚ) := l.any fun q => m.contains q
def three (l m n : List ℚ) := l.any fun q => m.contains q && n.contains q

theorem path_iff (l : List ℚ) (ρ : Unit → ℝ) :
    (path l).Holds ρ ↔ ∃ q ∈ l, ρ () = (q : ℝ) := by simp [path,x]

theorem pair_eq (l m : List ℚ) : solve ((path l).and (path m)) = two l m := by
  apply Bool.eq_iff_iff.mpr
  rw [solve,decideSat_iff _ _ (by simp)]
  simp only [Formula.Sat,Formula.Holds,path_iff,
    two,List.any_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨_,⟨q,hq,eq⟩,r,hr,er⟩
    exact ⟨q,hq,by rwa [Rat.cast_injective (eq.symm.trans er)]⟩
  · rintro ⟨q,hq,hr⟩
    exact ⟨fun _ => ↑q,⟨q,hq,rfl⟩,q,hr,rfl⟩

theorem triple_eq (l m n : List ℚ) :
    solve ((path l).and ((path m).and (path n))) = three l m n := by
  apply Bool.eq_iff_iff.mpr
  rw [solve,decideSat_iff _ _ (by simp)]
  simp only [Formula.Sat,Formula.Holds,path_iff,
    three,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨_,⟨q,hq,eq⟩,⟨r,hr,er⟩,t,ht,et⟩
    exact ⟨q,hq,by rwa [Rat.cast_injective (eq.symm.trans er)],
      by rwa [Rat.cast_injective (eq.symm.trans et)]⟩
  · rintro ⟨q,hq,hr,ht⟩
    exact ⟨fun _ => ↑q,⟨q,hq,rfl⟩,⟨q,hr,rfl⟩,q,ht,rfl⟩

def localTest (w : List Bool) :=
  let p := offsets [128,128] w
  let q := offsets [130,130] (w.drop 2)
  let r := offsets [129,129,129,131] (w.drop 4)
  (three p q r,two p q && two p r && two q r)

theorem test_eq (w : List Bool) : test w = localTest w := by
  simp [test,localTest,bridge,pair_eq,triple_eq]

theorem listed (w : List Bool) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons b w ih =>
    simp only [List.length_cons,words,List.mem_flatMap]
    exact ⟨w,ih,by cases b <;> simp⟩

def predicted (w : List Bool) := (permitted w,permitted w || w == List.replicate 8 true)

set_option maxHeartbeats 4000000 in
theorem law_check : ((words 8).all fun w => localTest w == predicted w) = true := by
  decide +kernel

theorem word_law (w : List Bool) (h : w.length = 8) : test w = predicted w := by
  rw [test_eq]
  have hw := listed w
  rw [h] at hw
  exact eq_of_beq (List.all_eq_true.mp law_check w hw)

theorem forced_last (w : List Bool) (h : w.length = 8) (joint : (test w).1 = true) :
    w[7]? = some false := by
  rw [word_law w h] at joint
  simp [predicted,permitted] at joint
  exact joint.1.2

assert_kernel_only word_law
assert_kernel_only forced_last
end TetraStereo.Combinatorics.Universal.Overlap
