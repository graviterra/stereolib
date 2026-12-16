import TetraStereo.Combinatorics.FourLawFeatures

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law
variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

variable {a b : ℕ}

def panel (L : List (Query n)) (x : ZMod n → Bool) : ℝ :=
  (L.map (fun t => inspect t x)).prod

theorem panel_order (L : List (Query n)) (h : ∀ t ∈ L, t.2.2.length ≤ a) :
    Order raw (a*L.length) (panel L) := by
  induction L with
  | nil => rw [List.length_nil,mul_zero]; exact Order.const 1
  | cons t L ih =>
    rw [List.length_cons,mul_add,mul_one,add_comm]
    exact ((inspect_order t).raise (h t (by simp))).mul (ih fun i hi =>
      h i (List.mem_cons_of_mem _ hi))

def sample (L : List (Query n)) (x : ZMod n → Bool) (d : ZMod n) (c : Bool) : ℝ :=
  (L.map (fun t => feature x (t.1.val*d) (xor t.2.1 c) t.2.2)).prod

def outer (L : List (Query n)) (x : ZMod n → Bool) :=
  ∑ d ∈ generators n, (sample L x d false + sample L x d true)

theorem panel_sum (L : List (Query n)) (x : ZMod n → Bool) :
    ∑ d ∈ generators n, pooled (panel L) x d = n * outer L x := by
  rw [outer,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨u,rfl⟩ := (mem_generators d).mp hd
  have e (i : ZMod n) (c : Bool) :
      panel L (orient c (step i u x)) = sample L x u.val c := by
    simp only [panel,sample,shifted,Units.val_mul]
  have h : (n:ℝ) * (sample L x u.val false + sample L x u.val true) =
      ∑ _i : ZMod n, (sample L x u.val false + sample L x u.val true) := by simp [ZMod.card,mul_add]
  rw [h,pooled]
  exact sum_congr rfl fun i _ => congrArg₂ (· + ·) (e i false) (e i true)

theorem outer_eq (eq : scans (a*b) w = scans (a*b) v)
    (L : List (Query n)) (l : L.length ≤ b) (h : ∀ t ∈ L, t.2.2.length ≤ a) :
    outer L w = outer L v := by
  have z := unit_pool eq ((panel_order L h).raise (Nat.mul_le_mul_left a l))
  rw [panel_sum,panel_sum] at z
  exact mul_left_cancel₀ (by have := NeZero.pos n; positivity : (n:ℝ) ≠ 0) z

/-- Two separate reconstruction hypotheses. Neither is an axiom of this file. -/
def TranslationBound (n a : ℕ) [NeZero n] : Prop :=
  ∀ x y : ZMod n → Bool, (∀ xs : List (ZMod n), xs.length ≤ a →
    trans xs x = trans xs y) → ∃ i, x = step i 1 y

def QuotientBound (n a b : ℕ) [NeZero n] : Prop :=
  ∀ x y : ZMod n → Bool, (∀ L : List (Query n), L.length ≤ b →
    (∀ t ∈ L, t.2.2.length ≤ a) → outer L x = outer L y) →
    ∃ (d : (ZMod n)ˣ) (c : Bool), ∀ xs : List (ZMod n), xs.length ≤ a →
      trans xs x = feature y d c xs

theorem compose_bounds (t : TranslationBound n a) (q : QuotientBound n a b) :
    orderAt n ≤ a*b := by
  apply cutoff.mpr
  intro x y eq
  obtain ⟨d,c,h⟩ := q x y (outer_eq eq)
  obtain ⟨i,e⟩ := t x (orient c (step 0 d y)) h
  apply has_view.mpr
  refine ⟨i*d.val,d,?_⟩
  rw [e]
  cases c
  · left; funext j; simp [step,orient,add_mul]
  right; funext j; simp [step,orient,flip,add_mul]

assert_kernel_only outer_eq
assert_kernel_only compose_bounds

end Law

end
end TetraStereo.Four
