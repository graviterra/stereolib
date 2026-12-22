import TetraStereo.Combinatorics.FourLawRSNineMoments
import TetraStereo.Combinatorics.FourLawVOrbit

/-!
# Affine presentations and containment counts for nine marked sites
-/

namespace TetraStereo.Four.Nine
open Finset Law.Spectral Law.Spectral.Anchor Law.Spectral.Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type*} [DecidableEq α] {A : Finset α} {X Y : Finset (Finset α)}

/-- Opposite presentations obtained by replacing exactly one mark. -/
def neighbors (A : Finset α) (Y : Finset (Finset α)) :=
  Y.filter (fun B => (A ∩ B).card = 8)

/-- Three marked sites suffice to cover all removed sites when the degree is
at most three. The triangle containing these sites has no neighbor through
it, so its completion count is at least fifteen. -/
theorem large_triangle (match6 : Matched X Y) (hA : A ∈ X) (hnot : A ∉ Y)
    (ha : A.card = 9) (hy : ∀ B ∈ Y, B.card = 9) (degree : (neighbors A Y).card ≤ 3) :
    ∃ T ∈ A.powersetCard 3, 15 ≤ (through X T).card := by
  let removed := (neighbors A Y).biUnion (fun B => A \ B)
  have hs : removed ⊆ A := by
    intro i hi
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hi
    exact (mem_sdiff.mp h).1
  have hd : removed.card ≤ 3 := by
    calc
      removed.card ≤ ∑ B ∈ neighbors A Y, (A \ B).card := card_biUnion_le
      _ = ∑ _B ∈ neighbors A Y, 1 := by
        refine sum_congr rfl fun B h => ?_
        rw [card_sdiff,ha,inter_comm,(mem_filter.mp h).2]
      _ ≤ 3 := by simpa using degree
  obtain ⟨T,hr,ht,tri⟩ := exists_subsuperset_card_eq hs hd (by omega)
  refine ⟨T, mem_powersetCard.mpr ⟨ht,tri⟩, ?_⟩
  by_contra! few
  obtain ⟨B,hB,hsub,hc⟩ := small_slice match6 hA hnot ha hy tri ht (by omega)
  have hlt : (A ∩ B).card < A.card := by omega
  obtain ⟨i,hi,hout⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hno : i ∉ B := fun hb => hout (mem_inter.mpr ⟨hi,hb⟩)
  exact hno (hsub (hr (mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hB,hc⟩,mem_sdiff.mpr ⟨hi,hno⟩⟩)))

variable {n : ℕ} [NeZero n] {x y : ZMod n → Bool}

/-- The support in the frame m. -/
def support (x : ZMod n → Bool) (m : Mount n) := ones (place x m)

/-- The distinct (uncomplemented) presentations as sets of marked sites. -/
def orbit (x : ZMod n → Bool) := univ.image (support x)

/-- Distinct frames give distinct presentations, i.e. trivial stabilizer. -/
def Asymmetric (x : ZMod n → Bool) := Function.Injective (support x)

theorem orbit_self (x : ZMod n → Bool) : ones x ∈ orbit x := by
  refine mem_image.mpr ⟨(1,0),mem_univ _,?_⟩
  have e : place x (1,0) = x := by funext i; simp [place,step]
  rw [support,e]

theorem outside (bad : x ∉ views y) : ones x ∉ orbit y := by
  intro h
  obtain ⟨m,_,hm⟩ := mem_image.mp h
  refine bad (has_view.mpr ⟨m.2,m.1,.inl ?_⟩)
  funext i
  have e : i ∈ support y m ↔ i ∈ ones x := by rw [hm]
  simp only [support,ones,mem_filter,mem_univ,true_and] at e
  exact Bool.eq_iff_iff.mpr e.symm

theorem orbit_size {B : Finset (ZMod n)} (h : B ∈ orbit y) :
    B.card = (ones y).card := by
  obtain ⟨m,_,rfl⟩ := mem_image.mp h
  have e : wt (place y m) = wt y := wt_step _ _ _
  rw [wt_card,wt_card] at e
  unfold support
  exact_mod_cast e

def occurrences (x : ZMod n → Bool) (T : Finset (ZMod n)) :=
  univ.filter (fun m : Mount n => T ⊆ support x m)

theorem through_eq (x : ZMod n → Bool) (T : Finset (ZMod n)) :
    through (orbit x) T = (occurrences x T).image (support x) := by
  ext B
  constructor
  · intro h
    obtain ⟨hB,hT⟩ := mem_filter.mp h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hB
    exact mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,hT⟩,rfl⟩
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hu,ht⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_image_of_mem _ hu, ht⟩

theorem indicator (x : ZMod n → Bool) (D : Finset (ZMod n)) :
    allUp D x = if D ⊆ ones x then 1 else 0 := by
  split
  · next h => exact prod_eq_one fun _ hi => if_pos (mem_filter.mp (h hi)).2
  · next h =>
    obtain ⟨i,hi,hmiss⟩ := not_subset.mp h
    have hf : ¬ x i = true := fun e => hmiss (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact prod_eq_zero hi (by simp [raw,hf])

theorem through_card (hx : Asymmetric x) (D : Finset (ZMod n)) :
    ((through (orbit x) D).card : ℝ) = total (allUp D) x := by
  rw [through_eq, card_image_of_injective _ hx]
  simp only [occurrences, support, Anchor.total, indicator, sum_boole]

/-- From the actual six-site measurement equality to distinct-presentation
containment counts. The frame injectivity assumptions remove multiplicities. -/
theorem matched_of_tie (t : Tie6 x y) (hx : Asymmetric x) (hy : Asymmetric y) :
    Matched (orbit x) (orbit y) := by
  intro D hD
  apply Nat.cast_injective (R := ℝ)
  rw [through_card hx, through_card hy]
  exact total_eq t ((match_order D).raise hD)

theorem large_of_tie (t : Tie6 x y) (bad : x ∉ views y)
    (hx : Asymmetric x) (hy : Asymmetric y) (ha : (ones x).card = 9)
    (degree : (neighbors (ones x) (orbit y)).card ≤ 3) :
    ∃ T ∈ (ones x).powersetCard 3, 15 ≤ (through (orbit x) T).card := by
  refine large_triangle (matched_of_tie t hx hy) (orbit_self x) (outside bad) ha ?_ degree
  intro B hB
  rw [orbit_size hB, ← ha]
  have e := t.same.symm
  rw [wt_card,wt_card] at e
  exact_mod_cast e

assert_kernel_only matched_of_tie
assert_kernel_only large_of_tie

end
end TetraStereo.Four.Nine
