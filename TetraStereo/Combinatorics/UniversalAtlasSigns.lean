import TetraStereo.Combinatorics.UniversalAtlasExchange
import TetraStereo.Combinatorics.UniversalAtlasLocal

/-!
# Sharing auxiliary signs on four labels

The signs are existential variables on all ordered quadruples, without
any assumption that those quadruples are chemical stereocentres.
The Boolean records strict positivity. The table fixes vanishing.
One common frame orientation suffices once the metric exists.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip

variable {I : Type} {D : I → I → ℝ} {cs : List (Constraint I)}
  {p : I → V} {b : Quad I → Bool}

def Codes (p : I → V) (b : Quad I → Bool) (q : Quad I) :=
  decide (0 < volume p q) = b q

def Oriented (D : I → I → ℝ) (cs : List (Constraint I)) (b : Quad I → Bool) (n : ℕ) :=
  ∀ xs : List I, xs.length ≤ n → ∃ p : I → V,
    TableOn D p xs ∧ Set.InjOn p {i | i ∈ xs} ∧
    (∀ c ∈ cs, support c ⊆ xs → c.Holds p) ∧
    ∀ q, labels q ⊆ xs → Codes p b q

theorem Oriented.forget {n : ℕ} (h : Oriented D cs b n) : AtMost D cs n := by
  intro xs len
  obtain ⟨v,d,inj,ok,_⟩ := h xs len
  exact ⟨v,d,inj,ok⟩

theorem Global.oriented (g : Global D cs) (n : ℕ) : ∃ b, Oriented D cs b n := by
  obtain ⟨v,d,inj,ok⟩ := g
  exact ⟨fun q => decide (0 < volume v q),fun _ _ =>
    ⟨v,fun i _ j _ => d i j,inj.injOn,fun c hc _ => ok c hc,fun _ _ => rfl⟩⟩

private theorem labels_hand (q : Quad I) :
    support (.hand (q 0) (q 1) (q 2) (q 3) .positive) = labels q := rfl

private theorem opposite (q : Quad I) (nz : volume p q ≠ 0) :
    Codes (-p) b q ↔ ¬ Codes p b q := by
  have e : volume (-p) q = -volume p q := volume_neg ..
  unfold Codes
  rw [e]
  rcases lt_or_gt_of_ne nz with neg|pos
  · simp [neg,not_lt.mpr neg.le]
  simp [pos,not_lt.mpr pos.le]

theorem Oriented.transfer (h : Oriented D cs b 5) (eq : ∀ i j, ‖p i-p j‖^2 = D i j)
    (xs : List I) (len : xs.length ≤ 5) :
    let fits := fun v : I → V =>
      (∀ c ∈ cs, support c ⊆ xs → c.Holds v) ∧ ∀ q, labels q ⊆ xs → Codes v b q
    fits p ∨ fits (-p) := by
  obtain ⟨u,tab,_,ok,bits⟩ := h xs len
  have carry (v : I → V)
      (a : ∀ c : Constraint I, support c ⊆ xs → (c.Holds u ↔ c.Holds v)) :
      (∀ c ∈ cs, support c ⊆ xs → c.Holds v) ∧ ∀ q, labels q ⊆ xs → Codes v b q := by
    refine ⟨fun c hc sub => (a c sub).mp (ok c hc sub),fun q sub => ?_⟩
    have e : 0 < volume u q ↔ 0 < volume v q :=
      a (.hand (q 0) (q 1) (q 2) (q 3) .positive) ((labels_hand q) ▸ sub)
    exact (decide_eq_decide.mpr e.symm).trans (bits q sub)
  exact (transport (p := u) (q := p) (xs := xs) fun i hi j hj =>
    (tab i hi j hj).trans (eq i j).symm).imp (carry p) (carry (-p))

theorem Oriented.orientation (h : Oriented D cs b 5) (eq : ∀ i j, ‖p i-p j‖^2 = D i j) :
    (∀ q, volume p q ≠ 0 → Codes p b q) ∨ (∀ q, volume (-p) q ≠ 0 → Codes (-p) b q) := by
  have same := exchange p (Codes p b) (by
    rintro q r nq nr ⟨ys,len,sq,sr⟩
    rcases h.transfer eq ys len with a|a
    · exact iff_of_true (a.2 q sq) (a.2 r sr)
    exact iff_of_false ((opposite q nq).mp (a.2 q sq)) ((opposite r nr).mp (a.2 r sr)))
  by_cases direct : ∀ q, volume p q ≠ 0 → Codes p b q
  · exact .inl direct
  push Not at direct
  obtain ⟨q,nq,bad⟩ := direct
  right
  intro r nr
  have nz : volume p r ≠ 0 := by
    rwa [show volume (-p) r = -volume p r from volume_neg ..,neg_ne_zero] at nr
  exact (opposite r nz).mpr (mt (same q r nq nz).mpr bad)

theorem Oriented.satisfies (h : Oriented D cs b 5) (eq : ∀ i j, ‖p i-p j‖^2 = D i j)
    (signs : ∀ q, volume p q ≠ 0 → Codes p b q) :
    ∀ c ∈ cs, c.Holds p := by
  intro c hc
  rcases h.transfer eq (support c) ((support_length c).trans (by decide)) with a|a
  · exact a.1 c hc (fun _ e => e)
  have rev := a.1 c hc (fun _ e => e)
  by_cases m : IsMetric c
  · exact (metric_neg m p).mp rev
  cases c <;> simp only [IsMetric] at m <;> try exact (m trivial).elim
  · rename_i o i j k s
    let q : Quad I := ![o,i,j,k]
    have nz : volume p q ≠ 0 := by
      change s.accepts (volumeAt o (-p) i j k) at rev
      rw [volume_neg] at rev
      change volumeAt o p i j k ≠ 0
      intro z
      cases s <;> simp [Sense.accepts,z] at rev
    have coded := a.2 q (show labels q ⊆ [o,i,j,k] from fun _ h => h)
    exact ((opposite q nz).mp coded (signs q nz)).elim

theorem Oriented.global (h : Oriented D cs b 5) (m : MetricPose D) : Global D cs := by
  obtain ⟨v,d,inj⟩ := m
  rcases h.orientation d with direct|rev
  · exact ⟨v,d,inj,h.satisfies d direct⟩
  have eq := fun i j => (neg_distance v i j).trans (d i j)
  exact ⟨-v,eq,fun _ _ e => inj (neg_injective e),h.satisfies eq rev⟩

assert_kernel_only Oriented.transfer
assert_kernel_only Oriented.orientation
assert_kernel_only Oriented.global
end TetraStereo.Combinatorics.UniversalStereo.Atlas
