import TetraStereo.Combinatorics.UniversalContactClampReal
import TetraStereo.Combinatorics.UniversalContactChart

/-!
# One base value works for every realizable weak sign pattern

For each contact project the geometric mean of its two possible
squared distances to the required interval. Evaluate the contact event
at this projection. Taking the minimum of all these limits and the
intrinsic cap preserves every feasible marked fan. This result concerns
a single common parameter and allows arbitrary overlap of the contacts.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan
open HexagonStrip Set
noncomputable section
variable {J E : Type} {l L M s : ℝ} {k : J → ℝ} {p : (Fin 3 ⊕ J) → V}
  {b : J → Bool} {es : List E} {i j : E → J} {lo hi : E → ℝ}

def edgeLimit (H a b u v : ℝ) := min H (event a b (max u (min v |a-b|)))

def common (H : ℝ) (k : J → ℝ) (es : List E) (i j : E → J) (lo hi : E → ℝ) :=
  es.foldr (fun e r => min (edgeLimit H (k (i e)) (k (j e)) (lo e) (hi e)) r) H

theorem le_common_iff {H : ℝ} :
    s ≤ common H k es i j lo hi ↔ s ≤ H ∧
      ∀ e ∈ es, s ≤ edgeLimit H (k (i e)) (k (j e)) (lo e) (hi e) := by
  unfold common
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.foldr_cons,le_min_iff,ih,List.forall_mem_cons]
    tauto

theorem common_cap {H : ℝ} : common H k es i j lo hi ≤ H :=
  (le_common_iff.mp le_rfl).1

theorem common_transfer (peak : Peak k M) (hk : ∀ i, 0 < k i)
    (hs : s ≤ min L (4-M)) (ok : FitsBands es i j lo hi (4-M) k b s) :
    let S := common (min L (4-M)) k es i j lo hi
    s ≤ S ∧ ∀ t ∈ Icc s S, FitsBands es i j lo hi (4-M) k b t := by
  have hit (e) (he : e ∈ es) := clamp_transfer (hk (i e)) (hk (j e))
    (min_le_right L (4-M)) (peak.strict hk)
    (sub_le_sub_left (peak.1 (i e)) 4) (sub_le_sub_left (peak.1 (j e)) 4) hs (ok e he)
  exact ⟨le_common_iff.mpr ⟨hs,fun e he => (hit e he).1⟩,
    fun t ht e he => (hit e he).2 t ht.1 ((le_common_iff.mp ht.2).2 e he)⟩

theorem common_iff (peak : Peak k M) (hl : 0 < l) (hk : ∀ x, 0 < k x) :
    let S := common (min L (4-M)) k es i j lo hi
    (System l L k (Contacts es i j lo hi)).Nonempty ↔
      l ≤ S ∧ ∃ b, FitsBands es i j lo hi (4-M) k b S := by
  dsimp only
  rw [peak.solve hl hk]
  constructor
  · rintro ⟨s,hs,b,hb⟩
    obtain ⟨up,all⟩ := common_transfer peak hk hs.2 hb
    exact ⟨hs.1.trans up,b,all _ ⟨up,le_rfl⟩⟩
  exact fun h => ⟨_,⟨h.1,common_cap⟩,h.2⟩

theorem common_motion [Finite J] [Nonempty J] (peak : Peak k M)
    (hl : 0 < l) (hk : ∀ x, 0 < k x)
    (hp : p ∈ System l L k (Contacts es i j lo hi)) (m : Marks b p) :
    let S := common (min L (4-M)) k es i j lo hi
    ∃ q, AtBase k S q ∧ Marks b q ∧
      JoinedIn (System l L k (Contacts es i j lo hi)) p q := by
  obtain ⟨s,hs,f⟩ := hp.1
  have pos := hl.trans_le hs.1
  have cap := peak.cap hk pos f
  have ok := (m.bands f pos cap (peak.strict hk)).mpr hp.2
  obtain ⟨up,all⟩ := common_transfer peak hk (le_min hs.2 cap) ok
  have a := hs.1.trans up
  have top : common (min L (4-M)) k es i j lo hi ≤ 4-M :=
    common_cap.trans (min_le_right _ _)
  obtain ⟨q,g,n⟩ := peak.marked hk (hl.trans_le a) top b
  have yes := (n.bands g (hl.trans_le a) top (peak.strict hk)).mp (all _ ⟨up,le_rfl⟩)
  exact ⟨q,g,n,(m.compatible n).join hl hk (contacts_screen _ _ _ _ _) hp
    ⟨⟨_,⟨a,common_cap.trans (min_le_left _ _)⟩,g⟩,yes⟩⟩

assert_kernel_only common_transfer
assert_kernel_only common_iff
assert_kernel_only common_motion
end
end TetraStereo.Combinatorics.Universal.Flip.Fan
