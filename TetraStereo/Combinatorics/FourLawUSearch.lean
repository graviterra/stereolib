import TetraStereo.Combinatorics.FourLawUBall

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
namespace Resolve
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}
variable {r : ℕ} {F : Fin r → Scalar n}

abbrev Oracle (n : ℕ) := Finset (ZMod n) → Word n → Bool

def extend (i : ZMod n) (p : Word n × Bool) : Word n :=
  fun j => if j = i then p.2 else p.1 j

/-- Process the tail first. The only branches made at a site are the
two binary labels. The filter uses just the supplied decision routine. -/
def front (test : Oracle n) : List (ZMod n) → Finset (Word n)
  | [] => ({fun _ => false} : Finset (Word n)).filter (test ∅ · = true)
  | i::L => (((front test L) ×ˢ (univ : Finset Bool)).image (extend i)).filter
      (test (insert i L.toFinset) · = true)

def Correct (x : Word n) (test : Oracle n) : Prop :=
  ∀ S b, test S b = true ↔ pass x S b

variable {test : Oracle n} {L : List (ZMod n)} {b : Word n}

theorem valid (h : Correct x test) (hb : b ∈ front test L) :
    clip L.toFinset b = b ∧ pass x L.toFinset b := by
  induction L generalizing b with
  | nil =>
    simp only [front,mem_filter,mem_singleton] at hb
    exact ⟨by rw [hb.1];funext i;simp [clip],(h _ _).mp hb.2⟩
  | cons i L ih =>
    rw [front,mem_filter] at hb
    rw [List.toFinset_cons]
    refine ⟨?_,(h _ _).mp hb.2⟩
    obtain ⟨⟨a,c⟩,g,rfl⟩ := mem_image.mp hb.1
    have u := (ih (mem_product.mp g).1).1
    funext j
    by_cases e : j = i
    · simp [clip,e]
    simpa [clip,extend,e] using congrFun u j

theorem survive (h : Correct x test) (a : pass x L.toFinset b) :
    clip L.toFinset b ∈ front test L := by
  induction L generalizing b with
  | nil =>
    rw [front,mem_filter]
    rw [List.toFinset_nil] at a ⊢
    exact ⟨mem_singleton.mpr (by funext i; simp [clip]),(h _ _).mpr (earlier (Subset.refl _) a)⟩
  | cons i L ih =>
    rw [front,mem_filter]
    rw [List.toFinset_cons] at a ⊢
    refine ⟨?_,(h _ _).mpr (earlier (Subset.refl _) a)⟩
    have t := ih (earlier (subset_insert i L.toFinset) a)
    rw [clip_clip (Subset.refl _)] at t
    refine mem_image.mpr ⟨(clip L.toFinset b,b i),mem_product.mpr ⟨t,mem_univ _⟩,?_⟩
    funext j
    by_cases e : j = i <;> simp [extend,clip,e]

theorem width (h : Correct x test) (L : List (ZMod n)) :
    (front test L).card ≤ (blocks x).card * (n+1) := by
  apply le_trans _ (cloud_bound x L.toFinset)
  exact card_le_card (fun _ b => (valid h b).elim covered)

assert_kernel_only width
assert_kernel_only survive

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
