import TetraStereo.Combinatorics.UniversalContactBranch
import TetraStereo.Combinatorics.UniversalContactWaypoint

/-!
# Global coordinates from a sign assignment at a fixed parameter

The very same marking b is used on all edges. A zero determinant
admits both marks. Pairwise allowed mark products are sufficient,
because the marked fan has a simultaneous realization.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip Set
noncomputable section
variable {J E : Type} {l L M H s : ℝ} {k : J → ℝ} {p : (Fin 3 ⊕ J) → V}
  {b : J → Bool} {es : List E} {i j : E → J} {lo hi : E → ℝ}

def Marks (b : J → Bool) (p : (Fin 3 ⊕ J) → V) : Prop :=
  ∀ i, Marked (b i) (orient (p ∘ cell i))

theorem code_marks {a : J → ℚ} (h : ∀ j, Signed (a j) (orient (p ∘ cell j))) :
    Marks (fun j => decide (0 < a j)) p := by
  intro j
  simp only [Marked,decide_eq_true_eq]
  split
  · exact ((h j).2.mp ‹_›).le
  exact not_lt.mp (mt (h j).2.mpr ‹_›)

theorem marks_exist (p : (Fin 3 ⊕ J) → V) : ∃ b, Marks b p := by
  refine ⟨fun j => decide (0 < orient (p ∘ cell j)),fun j => ?_⟩
  simp only [Marked,decide_eq_true_eq]
  split <;> order

theorem marked_pair {a b : Bool} {u v : ℝ} (x : Marked a u) (y : Marked b v) :
    Marked (a == b) (u*v) := by
  cases a <;> cases b <;> simp only [Marked,BEq.rfl,Bool.false_eq_true,↓reduceIte] at *
  · exact mul_nonneg_of_nonpos_of_nonpos x y
  · exact mul_nonpos_of_nonpos_of_nonneg x y
  · exact mul_nonpos_of_nonneg_of_nonpos x y
  exact mul_nonneg x y

theorem Marks.compatible {q : (Fin 3 ⊕ J) → V} (x : Marks b p) (y : Marks b q) :
    Compatible p q := by
  intro r
  simpa [Marked] using marked_pair (x r) (y r)

theorem Peak.strict (peak : Peak k M) (hk : ∀ j, 0 < k j) : 4-M < 4 := by
  obtain ⟨r,eq⟩ := peak.2
  exact sub_lt_self _ (eq ▸ hk r)

theorem Peak.cap (peak : Peak k M) (hk : ∀ j, 0 < k j) (hs : 0 < s)
    (f : AtBase k s p) : s ≤ 4-M := by
  obtain ⟨r,eq⟩ := peak.2
  rw [← eq]
  exact (f r).le hs (hk r)

theorem Peak.marked (peak : Peak k M) (hk : ∀ j, 0 < k j)
    (hs : 0 < s) (cap : s ≤ 4-M) (b : J → Bool) :
    ∃ p, AtBase k s p ∧ Marks b p := by
  obtain ⟨p,h⟩ := exists_marked_fan k s hs (cap.trans_lt (peak.strict hk)) hk
    (fun i => cap.trans (sub_le_sub_left (peak.1 i) 4)) b
  exact ⟨p,fun i => (h i).1,fun i => (h i).2⟩

def distBranch (H : ℝ) (k : J → ℝ) (b : J → Bool) (i j : J) (s : ℝ) :=
  branch H (k i) (k j) (b i == b j) s

def FitsBands (es : List E) (i j : E → J) (lo hi : E → ℝ)
    (H : ℝ) (k : J → ℝ) (b : J → Bool) (s : ℝ) : Prop :=
  ∀ e ∈ es, distBranch H k b (i e) (j e) s ∈ Icc (lo e) (hi e)

theorem Marks.dist (mark : Marks b p) (fit : AtBase k s p) (hs : 0 < s)
    (cap : s ≤ H) (ht : H < 4) (x y : J) :
    distBranch H k b x y s = sepSq p x y :=
  branch_eq (fit x) (fit y) hs cap ht (marked_pair (mark x) (mark y))

theorem Marks.bands (mark : Marks b p) (fit : AtBase k s p) (hs : 0 < s)
    (cap : s ≤ H) (ht : H < 4) :
    FitsBands es i j lo hi H k b s ↔ p ∈ Contacts es i j lo hi := by
  simp only [FitsBands,mark.dist fit hs cap ht,Contacts,Set.mem_setOf_eq]

theorem Peak.solve (peak : Peak k M) (hl : 0 < l) (hk : ∀ j, 0 < k j) :
    (System l L k (Contacts es i j lo hi)).Nonempty ↔
      ∃ s ∈ Icc l (min L (4-M)), ∃ b, FitsBands es i j lo hi (4-M) k b s := by
  constructor
  · rintro ⟨p,⟨s,hs,hp⟩,ok⟩
    have pos := hl.trans_le hs.1
    have cap := peak.cap hk pos hp
    obtain ⟨b,marks⟩ := marks_exist p
    exact ⟨s,⟨hs.1,le_min hs.2 cap⟩,b,(marks.bands hp pos cap (peak.strict hk)).mpr ok⟩
  rintro ⟨s,hs,b,ok⟩
  have pos := hl.trans_le hs.1
  obtain ⟨top,cap⟩ := le_min_iff.mp hs.2
  obtain ⟨p,hp,marks⟩ := peak.marked hk pos cap b
  exact ⟨p,⟨s,⟨hs.1,top⟩,hp⟩,(marks.bands hp pos cap (peak.strict hk)).mp ok⟩

assert_kernel_only Peak.marked
assert_kernel_only Marks.dist
assert_kernel_only Peak.solve
end
end TetraStereo.Combinatorics.Universal.Flip.Fan
