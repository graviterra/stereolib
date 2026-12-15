import TetraStereo.Combinatorics.UniversalContactCritical
import TetraStereo.Combinatorics.UniversalFlipFanExistence
import TetraStereo.Combinatorics.UniversalFlipFanPreserve

/-!
# Distinct labelled fan vertices at a finite contact event

A repeated tip parameter forces both opposite signs and strict clearance
from flattening. Both conditions persist as the base parameter decreases.
This permits selecting the least event of the same marked cell even though
its injective part need not be closed. No segment or steric condition
beyond the given contact bands is asserted.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open Set HexagonStrip
variable {J E : Type} {k : J → ℝ} {b : J → Bool} {i j : E → J} {lo hi : E → ℝ}
  {l L M s a : ℝ} {es : List E}

def DistinctMarks (s : ℝ) (k : J → ℝ) (b : J → Bool) : Prop :=
  ∀ x y, x ≠ y → k x = k y → s < 4-k x ∧ b x ≠ b y

theorem DistinctMarks.down (h : DistinctMarks s k b) (le : a ≤ s) :
    DistinctMarks a k b := by
  intro x y ne eq
  exact ⟨le.trans_lt (h x y ne eq).1,(h x y ne eq).2⟩

theorem simple_events [Finite E] [Nonempty J] (peak : Peak k M) (hl : 0 < l)
    (hk : ∀ x, 0 < k x) (full : ∀ e, e ∈ es) :
    (∃ p ∈ System l L k (Contacts es i j lo hi), Function.Injective p) ↔
      ∃ s, EventAt l (min L (4-M)) k i j lo hi s ∧ s ∈ Icc l (min L (4-M)) ∧
        ∃ b, FitsBands es i j lo hi (4-M) k b s ∧ DistinctMarks s k b := by
  constructor
  · rintro ⟨p,⟨⟨s,hs,hp⟩,ok⟩,inj⟩
    have pos := hl.trans_le hs.1
    have cap := peak.cap hk pos hp
    let b := fun x => decide (0 < orient (p ∘ cell x))
    have marks : Marks b p := by
      intro x
      simp only [b,Marked,decide_eq_true_eq]
      split <;> order
    have dist : DistinctMarks s k b := by
      intro x y ne eq
      exact ⟨Model.tied_strict hp pos hk inj ne eq,separates_of_injective pos hk hp inj x y ne eq⟩
    have inBand : s ∈ Icc l (min L (4-M)) := ⟨hs.1,le_min hs.2 cap⟩
    have f := (marks.bands hp pos cap (peak.strict hk)).mpr ok
    obtain ⟨a,_,ac,_,⟨A,fa⟩,_,ends⟩ := cell_ends (L := L) (b := b) (i := i) (j := j)
      (lo := lo) (hi := hi) peak hl hk full ⟨s,inBand,f⟩
    exact ⟨a,ac,A,b,fa,dist.down (ends s ⟨inBand,f⟩).1⟩
  rintro ⟨s,_,hs,b,f,d⟩
  have pos := hl.trans_le hs.1
  obtain ⟨top,cap⟩ := le_min_iff.mp hs.2
  obtain ⟨p,inj,h⟩ := marked_distinct pos hk (fun x => cap.trans (sub_le_sub_left (peak.1 x) 4))
    (fun x y ne eq => (d x y ne eq).1) (b := b) (fun x y ne eq => (d x y ne eq).2)
  have hp : AtBase k s p := fun x => (h x).1
  have marks : Marks b p := fun x => (h x).2
  exact ⟨p,⟨⟨s,⟨hs.1,top⟩,hp⟩,(marks.bands hp pos cap (peak.strict hk)).mp f⟩,inj⟩

assert_kernel_only DistinctMarks.down
assert_kernel_only simple_events

end TetraStereo.Combinatorics.Universal.Flip.Fan
