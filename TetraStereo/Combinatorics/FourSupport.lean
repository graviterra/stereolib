import TetraStereo.Combinatorics.FourPanel

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {S : Type} {k : ℕ}

/-- A signed population invisible to all order-k tests. Only the indicated
    finite support is counted. No normalization or integrality is required. -/
def Invisible (k : ℕ) (s : Finset (S → Bool)) (δ : (S → Bool) → ℝ) :=
  ∀ f, Order raw k f → ∑ x ∈ s, δ x * f x = 0

variable {s : Finset (S → Bool)} {δ : (S → Bool) → ℝ}

theorem Invisible.both (h : Invisible k s δ) (nz : ∃ x ∈ s, δ x ≠ 0) :
    (∃ x ∈ s, 0 < δ x) ∧ (∃ y ∈ s, δ y < 0) := by
  have total : ∑ x ∈ s, δ x = 0 := by
    simpa only [mul_one] using h _ ((Order.const 1).raise (Nat.zero_le k))
  obtain ⟨x,hx,t⟩ := nz
  constructor
  · by_contra! bad
    exact (sum_neg' bad ⟨x,hx,lt_of_le_of_ne (bad x hx) t⟩).ne total
  by_contra! bad
  exact (sum_pos' bad ⟨x,hx,lt_of_le_of_ne (bad x hx) t.symm⟩).ne total.symm

theorem Invisible.cut (h : Invisible (k+1) s δ) (i : S) (b : Bool) :
    Invisible k (s.filter fun x => x i = b) δ := by
  intro f hf
  let g := fun x : S → Bool => if x i = b then (1:ℝ) else 0
  have hg : Order raw 1 g := by
    cases b
    · have e : g = fun x => 1 - raw i x := by
        funext x; cases t : x i <;> simp [g,raw,t]
      rw [e]
      exact ((Order.const 1).raise (by decide)).sub (.point _)
    exact .point _
  rw [sum_filter]
  refine Eq.trans ?_ (h _ (hf.mul hg))
  apply sum_congr rfl
  intro x _
  by_cases eq : x i = b <;> simp [g,eq]

/-- Sharp support obstruction. A nonzero difference invisible at order k has
    at least 2^k DISTINCT witnesses of each sign. -/
theorem support_bound (h : Invisible k s δ) (nz : ∃ x ∈ s, δ x ≠ 0) :
    2^k ≤ (s.filter (fun x => 0 < δ x)).card ∧ 2^k ≤ (s.filter (fun x => δ x < 0)).card := by
  classical
  induction k generalizing s with
  | zero =>
    obtain ⟨⟨x,hx,u⟩,y,hy,v⟩ := h.both nz
    exact ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,u⟩⟩,card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,v⟩⟩⟩
  | succ k ih =>
    obtain ⟨⟨x,hx,u⟩,y,hy,v⟩ := h.both nz
    have sep : ∃ i, x i ≠ y i := by
      by_contra! same
      rw [funext same] at u
      exact u.not_ge v.le
    obtain ⟨i,ne⟩ := sep
    obtain ⟨a,b⟩ := ih (h.cut i (x i)) ⟨x,mem_filter.mpr ⟨hx,rfl⟩,u.ne'⟩
    obtain ⟨c,d⟩ := ih (h.cut i (y i)) ⟨y,mem_filter.mpr ⟨hy,rfl⟩,v.ne⟩
    have combine (P : (S → Bool) → Prop) [DecidablePred P]
        (l : 2^k ≤ ((s.filter fun z => z i = x i).filter P).card)
        (r : 2^k ≤ ((s.filter fun z => z i = y i).filter P).card) :
        2^(k+1) ≤ (s.filter P).card := by
      have dis : Disjoint ((s.filter fun z => z i = x i).filter P)
          ((s.filter fun z => z i = y i).filter P) := by
        simp only [disjoint_left,mem_filter]
        exact fun _ t j => ne (t.1.2.symm.trans j.1.2)
      rw [pow_succ,mul_two]
      refine (Nat.add_le_add l r).trans ?_
      rw [← card_union_of_disjoint dis]
      apply card_le_card
      intro z hz
      simp only [mem_union,mem_filter] at hz ⊢
      tauto
    exact ⟨combine _ a c,combine _ b d⟩

assert_kernel_only support_bound

end
end TetraStereo.Four
