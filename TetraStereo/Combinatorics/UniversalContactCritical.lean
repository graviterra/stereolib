import TetraStereo.Combinatorics.UniversalContactChart

/-!
# Exact extremal and sampling principle for three-dimensional contacts

The event theorem is independent of the chosen signs. Its hypotheses
are discharged by realizing every marked table before imposing contacts.
Both ends of each nonempty sign cell belong to the same small event list.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open Set HexagonStrip
noncomputable section

variable {J E : Type} {k : J → ℝ} {b : J → Bool} {i j : E → J} {lo hi : E → ℝ}
  {l L M : ℝ} {es : List E}

def EventAt (l H : ℝ) (k : J → ℝ) (i j : E → J) (lo hi : E → ℝ) (s : ℝ) : Prop :=
  Candidate l H (k ∘ i) (k ∘ j) lo hi s

theorem dist_circle (peak : Peak k M) (hk : ∀ x, 0 < k x) {s : ℝ} (pos : 0 < s)
    (cap : s ≤ 4-M) (b : J → Bool) (x y : J) :
    let d := distBranch (4-M) k b x y s
    0 ≤ d ∧ (4-s)*(4*k x*k y-(k x+k y-d)^2) = 4*k x*k y*d := by
  obtain ⟨p,h,m⟩ := peak.marked hk pos cap b
  dsimp only
  rw [m.dist h pos cap (peak.strict hk)]
  exact ⟨sq_nonneg _,pair_circle (h x) (h y) pos (cap.trans_lt (peak.strict hk))⟩

theorem cell_ends [Finite E] (peak : Peak k M) (hl : 0 < l) (hk : ∀ x, 0 < k x)
    (full : ∀ e, e ∈ es)
    (sol : ∃ s ∈ Icc l (min L (4-M)), FitsBands es i j lo hi (4-M) k b s) :
    let H := min L (4-M)
    let ok := fun s => s ∈ Icc l H ∧ FitsBands es i j lo hi (4-M) k b s
    ∃ a c, EventAt l H k i j lo hi a ∧ EventAt l H k i j lo hi c ∧ ok a ∧ ok c ∧
      ∀ s, ok s → s ∈ Icc a c := by
  let H := min L (4-M)
  let d := fun e => distBranch (4-M) k b (i e) (j e)
  have top : H ≤ 4-M := min_le_right _ _
  have ht := top.trans_lt (peak.strict hk)
  have ha (e) : 0 < (k ∘ i) e := hk _
  have hb (e) : 0 < (k ∘ j) e := hk _
  have cap (e) : H ≤ 4-(k ∘ i) e := top.trans (sub_le_sub_left (peak.1 _) _)
  have cont (e) : Continuous (d e) := branch_cont (peak.strict hk) _ _ _
  have info (e) (s) (h : s ∈ Icc l H) :=
    dist_circle peak hk (hl.trans_le h.1) (h.2.trans top) b (i e) (j e)
  have sat : ∃ s ∈ Icc l H, ∀ e, d e s ∈ Icc (lo e) (hi e) := by
    obtain ⟨s,h,f⟩ := sol
    exact ⟨s,h,fun e => f e (full e)⟩
  obtain ⟨a,A,ac,fa,ma⟩ := event_least ht ha hb cap cont (fun e s h => (info e s h).1)
    (fun e s h => (info e s h).2) sat
  obtain ⟨c,C,cc,fc,mc⟩ := event_greatest ht ha hb cap cont (fun e s h => (info e s h).1)
    (fun e s h => (info e s h).2) sat
  exact ⟨a,c,ac,cc,⟨A,fun e _ => fa e⟩,⟨C,fun e _ => fc e⟩,fun s h =>
    ⟨ma s h.1 (fun e => h.2 e (full e)),mc s h.1 (fun e => h.2 e (full e))⟩⟩

theorem finite_events [Finite E] (peak : Peak k M) (hl : 0 < l) (hk : ∀ x, 0 < k x)
    (full : ∀ e, e ∈ es) :
    (System l L k (Contacts es i j lo hi)).Nonempty ↔
      ∃ s, EventAt l (min L (4-M)) k i j lo hi s ∧ s ∈ Icc l (min L (4-M)) ∧
        ∃ b, FitsBands es i j lo hi (4-M) k b s := by
  rw [peak.solve hl hk]
  constructor
  · rintro ⟨s,h,b,f⟩
    obtain ⟨a,_,ac,_,⟨A,fa⟩,_⟩ := cell_ends (L := L) (b := b) (i := i) (j := j)
      (lo := lo) (hi := hi) peak hl hk full ⟨s,h,f⟩
    exact ⟨a,ac,A,b,fa⟩
  rintro ⟨s,_,h,f⟩
  exact ⟨s,h,f⟩

assert_kernel_only dist_circle
assert_kernel_only cell_ends
assert_kernel_only finite_events
end
end TetraStereo.Combinatorics.Universal.Flip.Fan
