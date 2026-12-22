import TetraStereo.Replication.DelayBalance
import TetraStereo.Replication.DelayPad
import TetraStereo.Replication.GraphOptimum

/-!
# An exact finite convex-hull criterion for the unrestricted delay

For every short word and every pair it tests, mark at least one of
the two rows as losing that word. The question is whether some marked
row must contain a balanced mixture. All repeated positions are tested.
-/
noncomputable section
namespace Replication.GraphMargin.DelayCover
open Finset
open scoped Classical
universe u v
variable {I : Type u} [Fintype I] (G : Graph I) {n : ℕ}

def words (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => range ((∑ i, ∑ k, G.q i k) + 2)).filter fun w =>
    0 < (∑ j, w j) ∧ ∃ i k, i ≠ k ∧ (∑ j, w j) ≤ G.q i k + 1

def covers (n : ℕ) : Finset (I → Finset (Fin n → ℕ)) :=
  (Fintype.piFinset fun _ => (words G n).powerset).filter fun D =>
    ∀ i k, i ≠ k → ∀ w ∈ words G n, (∑ j, w j) ≤ G.q i k + 1 → w ∈ D i ∨ w ∈ D k

theorem mem_words {i k : I} (e : i ≠ k) (w : Fin n → ℕ) (hp : 0 < ∑ j, w j)
    (hw : (∑ j, w j) ≤ G.q i k + 1) : w ∈ words G n := by
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,hp,i,k,e,hw⟩
  intro j
  apply mem_range.mpr
  have a := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have b := single_le_sum (f := G.q i) (fun _ _ => Nat.zero_le _) (mem_univ k)
  have c := single_le_sum (f := fun r => ∑ s, G.q r s) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact lt_of_le_of_lt (a.trans hw) (Nat.succ_lt_succ (Nat.lt_succ_of_le (b.trans c)))

theorem realization (hn : 0 < n) :
    (∃ u : I → Fin n → ℝ, Legal G u ∧ ∀ i, 0 < ∑ j, u i j) ↔
    ∃ D ∈ covers G n, ∀ i, ¬ Balanced (D i) := by
  constructor
  · rintro ⟨u,hu,hw⟩
    let D := fun i => (words G n).filter fun w => (∑ j, u i j * (w j : ℝ)) ≤ 0
    refine ⟨D,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      mem_powerset.mpr (filter_subset _ _),?_⟩,?_⟩
    · intro i k e w h l
      exact (hu.block i k e w l).imp (fun a => mem_filter.mpr ⟨h,a⟩)
        (fun a => mem_filter.mpr ⟨h,a⟩)
    · intro i
      exact (balance_iff hn _ (fun w h => (mem_filter.mp (mem_filter.mp h).1).2.1)).mpr
        ⟨u i,hu.cap i,hw i,fun w h => (mem_filter.mp h).2⟩
  · rintro ⟨D,hd,bad⟩
    obtain ⟨sub,h⟩ := mem_filter.mp hd
    have win (i : I) := (balance_iff hn (D i) fun w hw =>
      (mem_filter.mp (mem_powerset.mp (Fintype.mem_piFinset.mp sub i) hw)).2.1).mp (bad i)
    choose u cap pos neg using win
    have block (i k : I) (e : i ≠ k) (w : Fin n → ℕ) (hw : (∑ j, w j) ≤ G.q i k + 1) :
        (∑ j, u i j * (w j : ℝ)) ≤ 0 ∨ (∑ j, u k j * (w j : ℝ)) ≤ 0 := by
      by_cases p : 0 < ∑ j, w j
      · exact (h i k e w (mem_words G e w p hw) hw).imp (neg i w) (neg k w)
      · have z (j) : w j = 0 := by
          have t := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ j)
          omega
        simp [z]
    refine ⟨u,⟨cap,?_,block⟩,pos⟩
    intro i k j hi hk
    by_contra e
    have a := block i k e (fun t => if t = j then 1 else 0) (by simp)
    simp [mul_ite,hi.not_ge,hk.not_ge] at a

/-- A finite family of convex hull tests. The dimension is the requested
word length, independent of how many probes an experiment could use. -/
theorem short_iff (hn : 0 < n) :
    (∃ (J : Type v) (_ : Fintype J) (g : I → J → ℝ) (w : J → ℕ),
      Legal G g ∧ (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) ∧ (∑ j, w j) ≤ n) ↔
    ∃ D ∈ covers G n, ∀ i, ¬ Balanced (D i) :=
  (pad_iff G n).trans (realization G hn)

/-- It suffices to test a single length just below the path minimum.
The matching upper bound follows from the ordered construction. -/
theorem path_test (f : I → ℕ) (hf : Cheapest G f)
    (cost : (∑ i, paths G f i) = n+1) (hn : 0 < n) :
    Legal G (gains (ordered G f)) ∧
    (∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1) ∧
    ((∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g →
      ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
        (∑ i, paths G f i) ≤ ∑ j, w j) ↔
      ∀ D ∈ covers G n, ∃ i, Balanced (D i)) := by
  refine ⟨legal_gains (order_form G f hf.1),unit_totals G f,?_,?_⟩
  · intro lower D hd
    by_contra! bad
    obtain ⟨J,inst,g,w,hg,hw,hs⟩ := (short_iff.{u,v} G hn).mpr ⟨D,hd,bad⟩
    have := lower g hg w hw
    omega
  · intro hit J inst g hg w hw
    by_contra! small
    obtain ⟨D,hd,bad⟩ := (short_iff G hn).mp ⟨J,inst,g,w,hg,hw,by omega⟩
    obtain ⟨i,hi⟩ := hit D hd
    exact bad i hi

#print axioms mem_words
#print axioms realization
#print axioms short_iff
#print axioms path_test
end Replication.GraphMargin.DelayCover
