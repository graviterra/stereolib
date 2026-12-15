import TetraStereo.Combinatorics.UniversalChoiceBoxStep

/-!
# Exact root-code validity without existential elimination

Count all distinct roots strictly below the guaranteed upper bracket.
The requested zero-based rank must be smaller than this count.
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell

def bracket (q : List ℚ) : Bracket :=
  let r : ℚ := 2 ^ exponent q
  (-r,r)

theorem bracket_spec {c : RootCode} {x : ℝ} (h : Represents c x) :
    InBox x (bracket c.1) := by
  obtain ⟨a,b⟩ := abs_lt.mp (start_bound h)
  simpa only [InBox,bracket,Rat.cast_neg,Rat.cast_pow,Rat.cast_ofNat] using And.intro a.le b

theorem all_below (q : List ℚ) :
    rootRank q (bracket q).2 = (realRoots q).card := by
  unfold rootRank
  rw [Finset.filter_true_of_mem]
  exact fun x h => (bracket_spec (c := (q,rootRank q x)) ⟨h,rfl⟩).2

theorem rank_image (q : List ℚ) :
    (realRoots q).image (rootRank q) = Finset.range (realRoots q).card := by
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range,← all_below]
    exact rootRank_lt hx (bracket_spec (c := (q,rootRank q x)) ⟨hx,rfl⟩).2
  · rw [Finset.card_range,Finset.card_image_of_injOn]
    exact fun x hx y hy e => Represents.unique (c := (q,rootRank q y)) ⟨hx,e⟩ ⟨hy,rfl⟩

def checkCode (c : RootCode) : Bool :=
  before (rankQuery c.1) c.2 (bracket c.1).2

theorem checkCode_iff (c : RootCode) :
    checkCode c = true ↔ ∃ x, Represents c x := by
  rw [checkCode,before_rank,all_below,← Finset.mem_range,← rank_image,Finset.mem_image]
  rfl

theorem checkCode_unique (c : RootCode) :
    checkCode c = true ↔ ∃! x, Represents c x :=
  (checkCode_iff c).trans ⟨fun ⟨x,h⟩ => ⟨x,h,fun _ k => k.unique h⟩,fun h => h.exists⟩

assert_kernel_only bracket_spec
assert_kernel_only rank_image
assert_kernel_only checkCode_iff
assert_kernel_only checkCode_unique

end TetraStereo.Combinatorics.Universal.Choice
