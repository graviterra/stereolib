import TetraStereo.Combinatorics.UniversalContactCommon

/-!
# Exactly which orientation signs survive every contact

In a nonempty system, a tip is never flat exactly when the shared upper
endpoint lies strictly below its flattening threshold. A contact between
two other tips can lower this endpoint. Signs of the never-flat tips
classify motions, including cases with permanently flat tips.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan
open HexagonStrip Set
noncomputable section
variable {J E : Type} {l L M S : ℝ} {k : J → ℝ} {p q : (Fin 3 ⊕ J) → V}
  {b : J → Bool} {es : List E} {i j : E → J} {lo hi : E → ℝ}

def Live (S : ℝ) (k : J → ℝ) (x : J) := S < 4-k x

def signs (p : (Fin 3 ⊕ J) → V) (x : J) := decide (0 < orient (p ∘ cell x))

theorem signs_marked (p : (Fin 3 ⊕ J) → V) : Marks (signs p) p := by
  intro x
  simp only [Marked,signs,decide_eq_true_eq]
  split <;> order

theorem Marks.recovers (mark : Marks b p) {x : J} (nz : orient (p ∘ cell x) ≠ 0) :
    signs p x = b x := by
  have m := mark x
  cases e : b x <;> simp only [Marked,e,Bool.false_eq_true,↓reduceIte] at m
  · exact decide_eq_false (not_lt.mpr m)
  exact decide_eq_true (lt_of_le_of_ne m (Ne.symm nz))

variable (peak : Peak k M) (hl : 0 < l) (hk : ∀ x, 0 < k x)
    (cut : S = common (min L (4-M)) k es i j lo hi)
include peak hl hk cut

theorem advances (hp : p ∈ System l L k (Contacts es i j lo hi)) (m : Marks b p) :
    l ≤ S ∧ FitsBands es i j lo hi (4-M) k b S ∧
      ∀ x, Live S k x → orient (p ∘ cell x) ≠ 0 := by
  obtain ⟨s,hs,f⟩ := hp.1
  have pos := hl.trans_le hs.1
  have cap := peak.cap hk pos f
  have ok := (m.bands f pos cap (peak.strict hk)).mpr hp.2
  obtain ⟨up,all⟩ := common_transfer peak hk (le_min hs.2 cap) ok
  rw [cut]
  refine ⟨hs.1.trans up,all _ ⟨up,le_rfl⟩,fun x live flat => ?_⟩
  exact (up.trans_lt live).ne (((f x).flat_iff pos (hk x)).mp flat)

theorem cut_realizes (start : l ≤ S) (ok : FitsBands es i j lo hi (4-M) k b S) :
    ∃ p ∈ System l L k (Contacts es i j lo hi), AtBase k S p ∧ Marks b p := by
  have cap : S ≤ min L (4-M) := cut.trans_le common_cap
  obtain ⟨u,v⟩ := le_min_iff.mp cap
  have pos := hl.trans_le start
  obtain ⟨z,f,m⟩ := peak.marked hk pos v b
  exact ⟨z,⟨⟨_,⟨start,u⟩,f⟩,(m.bands f pos v (peak.strict hk)).mp ok⟩,f,m⟩

omit peak hl hk cut in
private theorem sign_eq (u v : ℝ) (a : u ≠ 0) (c : v ≠ 0) (h : 0 ≤ u*v) :
    decide (0 < u) = decide (0 < v) := by
  rcases lt_or_gt_of_ne a with ha|ha <;> rcases lt_or_gt_of_ne c with hb|hb
  · simp [ha.not_gt,hb.not_gt]
  · exact False.elim ((mul_neg_of_neg_of_pos ha hb).not_ge h)
  · exact False.elim ((mul_neg_of_pos_of_neg ha hb).not_ge h)
  simp [ha,hb]

theorem live_iff (start : (System l L k (Contacts es i j lo hi)).Nonempty) (x : J) :
    Live S k x ↔ ∀ z ∈ System l L k (Contacts es i j lo hi), orient (z ∘ cell x) ≠ 0 := by
  refine ⟨fun live z hz => (advances peak hl hk cut hz (signs_marked z)).2.2 x live,?_⟩
  intro never
  obtain ⟨p,hp⟩ := start
  have a := advances peak hl hk cut hp (signs_marked p)
  obtain ⟨z,hz,f,_⟩ := cut_realizes peak hl hk cut a.1 a.2.1
  have pos := hl.trans_le a.1
  exact ((f x).le pos (hk x)).lt_of_ne (mt ((f x).flat_iff pos (hk x)).mpr (never z hz))

theorem live_motion [Finite J] [Nonempty J]
    (hp : p ∈ System l L k (Contacts es i j lo hi))
    (hq : q ∈ System l L k (Contacts es i j lo hi)) :
    JoinedIn (System l L k (Contacts es i j lo hi)) p q ↔
      ∀ x, Live S k x → signs p x = signs q x := by
  have a := advances peak hl hk cut hp (signs_marked p)
  have d := advances peak hl hk cut hq (signs_marked q)
  constructor
  · intro path x live
    apply sign_eq _ _ (a.2.2 x live) (d.2.2 x live)
    by_contra! opp
    obtain ⟨w,hw,zero⟩ := Tree.must_zero path (cell x) opp
    exact (advances peak hl hk cut hw (signs_marked w)).2.2 x live zero
  intro eq
  obtain ⟨z,hz,f,m⟩ := cut_realizes peak hl hk cut a.1 a.2.1
  have both : Marks (signs q) z := by
    intro x
    by_cases live : Live S k x
    · rw [← eq x live]
      exact m x
    have top : S ≤ 4-M := cut.trans_le (common_cap.trans (min_le_right _ _))
    have hi : S ≤ 4-k x := top.trans (sub_le_sub_left (peak.1 x) _)
    have flat := ((f x).flat_iff (hl.trans_le a.1) (hk x)).mpr
      (hi.antisymm (not_lt.mp live))
    simp [Marked,flat]
  have screen := contacts_screen es i j lo hi
  exact (((signs_marked p).compatible m).join hl hk screen hp hz).trans
    (((signs_marked q).compatible both).join hl hk screen hq hz).symm

assert_kernel_only advances
assert_kernel_only cut_realizes
assert_kernel_only live_iff
assert_kernel_only live_motion
end
end TetraStereo.Combinatorics.Universal.Flip.Fan
