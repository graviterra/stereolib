import TetraStereo.Combinatorics.UniversalMolFluxDepthRingGap
import TetraStereo.Combinatorics.UniversalMolFluxDepthRingInner

/-!
# Five independent signs determine the left rail

The first two and last two edges can each point up or down. All
intervening edges share one sign. Summing the chosen increments on
both rails constructs a witness with the required joins. The count
is for sign words on a labelled left rail. It does not identify
reflections or count all possible choices on the other rail.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring

abbrev RailWord (n : ℕ) := Fin (top n) → Bool
abbrev FiveSigns := Fin 5 → Bool

/-- A true bit records increasing height on the left edge starting at i. -/
noncomputable def word (n : ℕ) (z : Profile) : RailWord n := fun i =>
  decide (0 < z (i.val+1) false - z i.val false)

def block (n i : ℕ) : Fin 5 :=
  if i = 0 then 0 else if i = 1 then 1 else if i ≤ 2*n-2 then 2
  else if i = 2*n-1 then 3 else 4

def fiveWord (n : ℕ) (a : FiveSigns) : RailWord n := fun i => a (block n i.val)

variable {n : ℕ}

private theorem allBlocks (hn : 3 ≤ n) : Function.Surjective
    (fun i : Fin (top n) => block n i.val) := by
  intro j
  fin_cases j
  · exact ⟨⟨0,by unfold top; omega⟩,by simp [block]⟩
  · exact ⟨⟨1,by unfold top; omega⟩,by simp [block]⟩
  · exact ⟨⟨2,by unfold top; omega⟩,by simp [block,show 2 ≤ 2*n-2 by omega]⟩
  · exact ⟨⟨2*n-1,by unfold top; omega⟩,by
      simp [block,show 2*n-1 ≠ 0 by omega,show 2*n-1 ≠ 1 by omega,
        show ¬2*n-1 ≤ 2*n-2 by omega]⟩
  exact ⟨⟨2*n,by unfold top; omega⟩,by
    simp [block,show 2*n ≠ 0 by omega,show 2*n ≠ 1 by omega,
      show ¬2*n ≤ 2*n-2 by omega,show 2*n ≠ 2*n-1 by omega]⟩

theorem fiveWord_injective (hn : 3 ≤ n) : Function.Injective (fiveWord n) := by
  intro a b h
  funext j
  obtain ⟨i,rfl⟩ := allBlocks hn j
  exact congrFun h i

/-- The same cumulative height on each rail. -/
noncomputable def fromFive (n : ℕ) (a : FiveSigns) : Profile :=
  fun i _ => ∑ j ∈ Finset.range i, if a (block n j) then (1:ℝ) else -1

theorem fromFive_step (n : ℕ) (a : FiveSigns) (i : ℕ) (b : Bool) :
    fromFive n a (i+1) b - fromFive n a i b = if a (block n i) then 1 else -1 := by
  simp [fromFive,Finset.sum_range_succ]

theorem fromFive_word (n : ℕ) (a : FiveSigns) :
    word n (fromFive n a) = fiveWord n a := by
  funext i
  cases h : a (block n i.val) <;> simp [word,fiveWord,fromFive_step,h]

theorem fromFive_valid (hn : 3 ≤ n) (a : FiveSigns) :
    joins n (fromFive n a) ∧ units n (fromFive n a) ∧ Steady n (fromFive n a) := by
  refine ⟨⟨rfl,rfl⟩,?_,?_⟩
  · intro i _ b
    rw [fromFive_step]
    split <;> norm_num
  have mid : 2 ≤ 2*n-2 := by omega
  intro i lo hi
  rw [fromFive_step,fromFive_step n a 2]
  simp [block,show i ≠ 0 by omega,show i ≠ 1 by omega,hi,mid]

theorem steady_word (hn : 3 ≤ n) {z : Profile} (hz : Steady n z) :
    ∃ a : FiveSigns, fiveWord n a = word n z := by
  let t (i : ℕ) : Bool := decide (0 < z (i+1) false - z i false)
  refine ⟨![t 0,t 1,t 2,t (2*n-1),t (2*n)],?_⟩
  funext i
  have hi : i.val < 2*n+1 := i.isLt
  unfold fiveWord block
  split
  · rename_i eq; simp [word,t,eq]
  split
  · rename_i eq; simp [word,t,eq]
  split
  · rename_i h
    simp [word,t,hz i.val (by omega) h]
  split
  · rename_i eq; simp [word,t,eq]
  simp [word,t,show i.val = 2*n by omega]

assert_kernel_only fiveWord_injective
assert_kernel_only fromFive_step
assert_kernel_only fromFive_word
assert_kernel_only fromFive_valid
assert_kernel_only steady_word

def SteadyWord (n : ℕ) (w : RailWord n) : Prop :=
  ∃ z, joins n z ∧ units n z ∧ Steady n z ∧ word n z = w

def SimpleWord (n : ℕ) (w : RailWord n) : Prop :=
  ∃ z, Simple n z ∧ word n z = w

theorem steadyWord_iff (hn : 3 ≤ n) (w : RailWord n) :
    SteadyWord n w ↔ ∃ a, fiveWord n a = w := by
  constructor
  · rintro ⟨z,_,_,h,rfl⟩
    exact steady_word hn h
  rintro ⟨a,rfl⟩
  obtain ⟨j,u,h⟩ := fromFive_valid hn a
  exact ⟨_,j,u,h,fromFive_word n a⟩

noncomputable def steadyWordEquiv (hn : 3 ≤ n) :
    FiveSigns ≃ {w : RailWord n // SteadyWord n w} :=
  Equiv.ofBijective
    (fun a => ⟨fiveWord n a,(steadyWord_iff hn _).mpr ⟨a,rfl⟩⟩)
    ⟨fun _ _ h => fiveWord_injective hn (congrArg Subtype.val h),by
      intro w
      obtain ⟨a,h⟩ := (steadyWord_iff hn _).mp w.property
      exact ⟨a,Subtype.ext h⟩⟩

theorem steadyWord_card (hn : 3 ≤ n) :
    Nat.card {w : RailWord n // SteadyWord n w} = 32 := by
  rw [← Nat.card_congr (steadyWordEquiv hn),Nat.card_eq_fintype_card]
  simp [FiveSigns]

theorem simpleWord_iff (hn : 3 ≤ n)
    (spec : ∀ {z : Profile}, Simple n z ↔ joins n z ∧ units n z ∧ Steady n z)
    (w : RailWord n) :
    SimpleWord n w ↔ ∃ a, fiveWord n a = w := by
  rw [← steadyWord_iff hn]
  simp only [SimpleWord,SteadyWord,spec,and_assoc]

theorem simpleWord_card (hn : 3 ≤ n)
    (spec : ∀ {z : Profile}, Simple n z ↔ joins n z ∧ units n z ∧ Steady n z) :
    Nat.card {w : RailWord n // SimpleWord n w} = 32 := by
  have same : SimpleWord n = SteadyWord n := funext fun w =>
    propext ((simpleWord_iff hn spec w).trans (steadyWord_iff hn w).symm)
  rw [same,steadyWord_card hn]

assert_kernel_only steadyWord_iff
assert_kernel_only steadyWordEquiv
assert_kernel_only steadyWord_card
assert_kernel_only simpleWord_iff
assert_kernel_only simpleWord_card

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring
