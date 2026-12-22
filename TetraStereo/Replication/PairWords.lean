import TetraStereo.Replication.PairNecessity

/-!
# The shortest possible fixed panels are rigid

Write n+1 for the least integer k with B ≤ k g. At length n+2
one must measure each pure direction and every (n+1) eᵢ + eⱼ.
-/
noncomputable section
namespace Replication.PairPanel
open Finset

variable {I J : Type*} [Fintype I] [DecidableEq I]
variable {g B : ℝ} {n : ℕ} {P : J → I → ℕ}

def counts (p : I → ℕ) (j : I) : ℝ := p j

def Pure (i : I) (p : I → ℕ) : Prop := 0 < p i ∧ ∀ j, j ≠ i → p j = 0

def Hits (n : ℕ) (ij : I × I) (p : I → ℕ) : Prop :=
  if ij.1 = ij.2 then Pure ij.1 p else p = word (n+1) ij

/-- Integrality leaves a single possible mixed row in a strong cone
once a second positive entry is specified. -/
theorem forced_word (hg : 0 < g) (hB : g < B) (hlo : (n : ℝ) * g < B)
    {i j : I} (hj : j ≠ i) {p : I → ℕ} (hs : Strong g B i (counts p))
    (hcost : ∑ l, p l ≤ n+2) (hp : 0 < p j) :
    p = word (n+1) (i,j) := by
  have hrest := rest_ge (p := counts p) (fun l => Nat.cast_nonneg _) hj
  have he : (1 : ℝ) ≤ counts p j := by unfold counts; exact_mod_cast (show 1 ≤ p j from hp)
  have hi : n < p i := by
    by_contra! h
    have h' : counts p i ≤ (n : ℝ) := by unfold counts; exact_mod_cast h
    linarith [hs.2, mul_le_mul_of_nonneg_left (he.trans hrest) (hg.trans hB).le,
      mul_le_mul_of_nonneg_left h' hg.le]
  rw [← add_sum_erase univ p (mem_univ i),
      ← add_sum_erase (univ.erase i) p (mem_erase.mpr ⟨hj, mem_univ j⟩)] at hcost
  funext l
  by_cases hil : i = l
  · subst l
    simp only [word, if_true, if_neg hj]
    omega
  by_cases hjl : j = l
  · subst l
    simp only [word, if_true, if_neg hil]
    omega
  have hl : p l ≤ ∑ a ∈ (univ.erase i).erase j, p a :=
    single_le_sum (f := p) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨Ne.symm hjl, mem_erase.mpr ⟨Ne.symm hil, mem_univ _⟩⟩)
  simp only [word, if_neg hil, if_neg hjl]
  omega

variable [Fintype J]

theorem mandatory [Nontrivial I] (hg : 0 < g) (hB : g < B) (hlo : (n : ℝ) * g < B)
    (cap : ∀ a, ∑ l, P a l ≤ n+2) (ok : Identifies g B (fun a => counts (P a))) (ij : I × I) :
    ∃ a, Hits n ij (P a) := by
  rcases ij with ⟨i,j⟩
  have kern := necessary hg hB (P := fun a => counts (P a))
    (fun _ _ => Nat.cast_nonneg _) ok i
  by_cases he : i = j
  · subst j
    simp only [Hits, if_true]
    by_contra! none
    let w := fun t => if i = t then (1 : ℝ) else -((n : ℝ)+1)
    have zero : w = 0 := by
      apply kern
      intro a ha
      have pos : 0 < P a i := by
        have h := ha.1
        simpa [counts] using h
      have hex : ∃ t, t ≠ i ∧ 0 < P a t := by
        by_contra! h
        exact none a ⟨pos, fun t ht => Nat.eq_zero_of_le_zero (h t ht)⟩
      obtain ⟨t, ht, hpt⟩ := hex
      rw [forced_word hg hB hlo ht ha (cap a) hpt]
      change score (panel (n+1) (i,t)) w = 0
      rw [panel_score]
      simp [w, Ne.symm ht]
      ring
    have h := congrFun zero i
    simp [w] at h
  · simp only [Hits, if_neg he]
    by_contra! none
    let w := fun t => if j = t then (1 : ℝ) else 0
    have zero : w = 0 := by
      apply kern
      intro a ha
      have h : P a j = 0 := by
        by_contra hn
        exact none a (forced_word hg hB hlo (Ne.symm he) ha (cap a) (Nat.pos_of_ne_zero hn))
      simp [score, w, counts, mul_ite, sum_ite_eq, h]
    have h := congrFun zero j
    simp [w] at h

/-- No number of shorter words suffices. -/
theorem too_short [Nontrivial I] (hg : 0 < g) (hB : g < B) (hlo : (n : ℝ) * g < B)
    (cap : ∀ a, ∑ l, P a l ≤ n+1) : ¬ Identifies g B (fun a => counts (P a)) := by
  intro ok
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  obtain ⟨a, ha⟩ := mandatory hg hB hlo (fun a => (cap a).trans (Nat.le_succ _)) ok (i,j)
  simp only [Hits, if_neg hij] at ha
  have c := cap a
  rw [ha, word_cost] at c
  omega

omit [DecidableEq I] in
lemma pure_score {i : I} {p : I → ℕ} (h : Pure i p) (x : I → ℝ) :
    score (counts p) x = (p i : ℝ) * x i := by
  unfold score
  rw [sum_eq_single i]
  · rfl
  · intro j _ hj
    simp [counts, h.2 j hj]
  · simp

omit [DecidableEq I] in
lemma pure_observe {i : I} {p : I → ℕ} (h : Pure i p) (x y : I → ℝ) :
    observe (counts p) x y = (p i : ℝ) * max (x i) (y i) := by
  rw [observe, pure_score h, pure_score h, mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]

lemma hits_observe {ij : I × I} {p : I → ℕ} (h : Hits n ij p) {x y u v : I → ℝ}
    (e : observe (counts p) x y = observe (counts p) u v) :
    observe (panel (n+1) ij) x y = observe (panel (n+1) ij) u v := by
  rcases ij with ⟨i,j⟩
  by_cases hij : i = j
  · subst j
    simp only [Hits, if_true] at h
    rw [pure_observe h, pure_observe h] at e
    have he := mul_left_cancel₀ (Nat.cast_pos (α := ℝ) |>.mpr h.1).ne' e
    have hw : Pure i (word (n+1) (i,i)) := by
      exact ⟨by simp [word], fun l hl => by simp [word, Ne.symm hl]⟩
    change observe (counts (word (n+1) (i,i))) x y = observe (counts (word (n+1) (i,i))) u v
    rw [pure_observe hw, pure_observe hw, he]
  · simp only [Hits, if_neg hij] at h
    subst p
    exact e

omit [Fintype J] in
theorem complete (hg : 0 < g) (hhi : B ≤ ((n : ℝ) + 1) * g)
    (h : ∀ ij, ∃ a, Hits n ij (P a)) : Identifies g B (fun a => counts (P a)) := by
  intro x y u v hxy huv data
  apply sufficient (n+1) hg (by push_cast; exact hhi) x y u v hxy huv
  intro ij
  obtain ⟨a, ha⟩ := h ij
  exact hits_observe ha (data a)

theorem classification [Nontrivial I] (hg : 0 < g) (hB : g < B)
    (hlo : (n : ℝ) * g < B) (hhi : B ≤ ((n : ℝ)+1) * g)
    (cap : ∀ a, ∑ l, P a l ≤ n+2) :
    Identifies g B (fun a => counts (P a)) ↔ ∀ ij, ∃ a, Hits n ij (P a) :=
  ⟨fun ok => mandatory hg hB hlo cap ok, complete hg hhi⟩

#print axioms forced_word
#print axioms mandatory
#print axioms too_short
#print axioms classification
end Replication.PairPanel
