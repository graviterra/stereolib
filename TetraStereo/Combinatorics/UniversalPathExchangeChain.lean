import TetraStereo.Combinatorics.UniversalPathExchangeGraph

/-! # An inclusion-minimal disagreement of arbitrary length

At a planar methylene, exchanging the two hydrogen positions is exactly
a vertical reflection. Along a chain of nonzero heights, an opposite
boundary condition can be met iff one can afford to break a link. -/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Exchange
open HexagonStrip Atlas.Height Reach
noncomputable section

variable {I : Type}

theorem planar_exchange {l r : I → I} {p : I → V} (ρ : ℝ) (i : I) (e : Bool)
    (flat : p i 2 = 0) (left : p (l i) 2 = 0) (right : p (r i) 2 = 0) :
    atoms l r p ρ (i,some (!e)) = turn (atoms l r p ρ (i,some e)) := by
  apply swap_coord (q := p) l r (i,some e) ρ true
  intro j hj
  have hz : p j 2 = 0 := by
    rcases hj with eq | ⟨_,eq|eq⟩
    · exact (show i = j from eq) ▸ flat
    · exact (show l i = j from eq) ▸ left
    exact (show r i = j from eq) ▸ right
  ext k
  fin_cases k <;> simp [change,turn,hz]

def gap (p : ℕ → V) (i : ℕ) := |4 * p i 2 * p (i+1) 2|

def error (p : ℕ → V) (f : ℕ → Bool) (i : ℕ) :=
  |table (flipped p f) i (i+1) - table p i (i+1)|

theorem error_eq (p : ℕ → V) (f : ℕ → Bool) (i : ℕ) :
    error p f i = if f i = f (i+1) then 0 else gap p i := by
  have identity (a b : V) : ‖a-turn b‖^2 - ‖a-b‖^2 = 4*a 2*b 2 := by
    rw [Transcript.xyz,Transcript.xyz]
    simp [turn]
    ring
  unfold error table flipped
  cases f i <;> cases f (i+1) <;> simp only [change,if_true,if_false,
    Bool.false_eq_true,Bool.true_eq_false,turn_sq,sub_self,abs_zero]
  · rw [identity]; rfl
  rw [norm_sub_rev,norm_sub_rev (p i),identity]
  unfold gap
  congr 1
  ring

theorem broken {f : ℕ → Bool} {n : ℕ} (ends : f 0 ≠ f n) :
    ∃ i < n, f i ≠ f (i+1) := by
  by_contra! same
  apply ends
  have walk (j : ℕ) (le : j ≤ n) : f 0 = f j := by
    induction j with
    | zero => rfl
    | succ j ih => exact (ih (by omega)).trans (same _ le)
  exact walk n le_rfl

def cut (j i : ℕ) := decide (j < i)

theorem cut_eq (j i : ℕ) : cut j i = cut j (i+1) ↔ i ≠ j := by
  simp only [cut,decide_eq_decide]
  omega

theorem budget_iff (p : ℕ → V) (n : ℕ) (ε : ℕ → ℝ) (nonneg : ∀ i, 0 ≤ ε i) :
    (∃ f : ℕ → Bool, f 0 ≠ f n ∧ ∀ i < n, error p f i ≤ ε i) ↔
    ∃ i < n, gap p i ≤ ε i := by
  constructor
  · rintro ⟨f,ends,all⟩
    obtain ⟨i,lt,ne⟩ := broken ends
    exact ⟨i,lt,by simpa only [error_eq,if_neg ne] using all i lt⟩
  rintro ⟨j,hj,le⟩
  refine ⟨cut j,by simp [cut,hj],?_⟩
  intro i _
  simp only [error_eq,cut_eq]
  split
  · exact nonneg i
  next e => exact (not_ne_iff.mp e).symm ▸ le

theorem minimal (p : ℕ → V) (n : ℕ) (off : ∀ i ≤ n, p i 2 ≠ 0) :
    (∀ f : ℕ → Bool, f 0 ≠ f n → ∃ i < n, error p f i ≠ 0) ∧
    (∀ j < n, ∃ f : ℕ → Bool, f 0 ≠ f n ∧ ∀ i < n, i ≠ j → error p f i = 0) := by
  constructor
  · intro f h
    obtain ⟨i,lt,ne⟩ := broken h
    refine ⟨i,lt,?_⟩
    rw [error_eq,if_neg ne,gap]
    exact abs_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (off i lt.le)) (off _ lt))
  intro j h
  refine ⟨cut j,by simp [cut,h],fun i _ ne => ?_⟩
  rw [error_eq,if_pos ((cut_eq j i).mpr ne)]

assert_kernel_only planar_exchange
assert_kernel_only error_eq
assert_kernel_only budget_iff
assert_kernel_only minimal
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Exchange
