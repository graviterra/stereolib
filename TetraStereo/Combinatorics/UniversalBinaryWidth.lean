import TetraStereo.Combinatorics.UniversalBinaryProject
import TetraStereo.Combinatorics.UniversalBinaryRational

/-!
# No new endpoint precision is needed for the whole table

Merging selects an existing lower and upper endpoint independently.
Empty and strictness codes require a single bit per unsigned word.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open UniversalStereo UniversalCarbon HexagonStrip

def Fits (B : ℕ) (b : Band) : Prop :=
  (Fraction.encode (b.lower.getD 0)).width ≤ B ∧
  (Fraction.encode (b.upper.getD 0)).width ≤ B

theorem Cut.meet_point (a b : Cut) :
    (a.meet b).point = a.point ∨ (a.meet b).point = b.point := by
  obtain ⟨_|x,s⟩ := a <;> obtain ⟨_|y,t⟩ := b <;> simp [meet]
  split_ifs <;> simp

theorem Fits.inter {B : ℕ} {a b : Band} (ha : Fits B a) (hb : Fits B b) :
    Fits B (intersect a b) := by
  constructor
  · change (Fraction.encode (((lo a).meet (lo b)).point.getD 0)).width ≤ B
    rcases Cut.meet_point (lo a) (lo b) with h|h
    · rw [h]; exact ha.1
    rw [h]; exact hb.1
  · have opp (d : Band) : (hi d).point.map Neg.neg = d.upper := by
      obtain ⟨l,_|u,s,t⟩ := d <;> simp [hi]
    change (Fraction.encode ((((hi a).meet (hi b)).point.map Neg.neg).getD 0)).width ≤ B
    rcases Cut.meet_point (hi a) (hi b) with h|h
    · rw [h,opp]; exact ha.2
    rw [h,opp]; exact hb.2

private theorem small (q : ℚ) (h : q = 0 ∨ q = 1 ∨ q = -1) :
    (Fraction.encode q).width ≤ 1 := by
  rcases h with rfl|rfl|rfl <;> decide

theorem one_bit {B : ℕ} (hb : 1 ≤ B) :
    (Fraction.encode 0).width ≤ B := (small _ (.inl rfl)).trans hb

theorem tight_width {B : ℕ} (hb : 1 ≤ B) (bs : List Band) (h : ∀ b ∈ bs, Fits B b) :
    Fits B (tight bs) := by
  induction bs with
  | nil => exact ⟨one_bit hb,one_bit hb⟩
  | cons a bs ih =>
    exact (h a (by simp)).inter (ih fun b m => h b (List.mem_cons_of_mem a m))

theorem entry_width {B : ℕ} (hb : 1 ≤ B) (bs : List Band) (h : ∀ b ∈ bs, Fits B b)
    (t : Port) : (Fraction.encode (entry bs t)).width ≤ B := by
  cases t with
  | active =>
    apply le_trans _ hb
    apply small
    simp only [entry]
    split <;> simp
  | mode b =>
    apply le_trans _ hb
    apply small
    cases b <;> simp only [entry,mode] <;> split_ifs <;> simp
  | value b =>
    cases b
    · exact (tight_width hb bs h).1
    exact (tight_width hb bs h).2

variable {I : Type} [DecidableEq I]

def InputWidth (B : ℕ) (cs : List (Constraint I)) := 1 ≤ B ∧ ∀ c ∈ cs, Fits B (band c)

theorem pins_width {B : ℕ} {cs : List (Constraint I)} (h : InputWidth B cs) (i : Name I) :
    (Fraction.encode (pins cs i)).width ≤ B := by
  rcases i with _|⟨k,t⟩
  · exact one_bit h.1
  apply entry_width h.1 (buckets cs k) _ t
  intro b hb
  obtain ⟨c,hc,_,rfl⟩ := (buckets_mem _ _ _).mp hb
  exact h.2 c hc

assert_kernel_only Cut.meet_point
assert_kernel_only pins_width
end TetraStereo.Combinatorics.Universal.Binary
