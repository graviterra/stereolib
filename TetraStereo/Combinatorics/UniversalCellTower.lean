import TetraStereo.Combinatorics.UniversalCellTowerBasic

/-!
# Correctness of the vertical derivative tower

Every entry has a derivative which either vanishes everywhere or occurs
earlier in the list. Consequently equal prefix signs force equal signs
of the next derivative, even at different base points. The full list
determines every Boolean combination of the input comparisons.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

variable {α : Type}

theorem diff_degree (e : Expr (Option α)) : degree (diff e) ≤ degree e - 1 := by
  induction e with
  | var i => cases i <;> simp [degree,diff,OfNat.ofNat]
  | rat => simp [degree,diff,OfNat.ofNat]
  | add a b l r | sub a b l r =>
    simp only [diff,degree]
    omega
  | mul a b l r =>
    rw [diff]
    split_ifs <;> simp only [degree] <;> omega

theorem diff_constant (e : Expr (Option α)) (h : degree e = 0) (z : Option α → ℝ) :
    (diff e).eval z = 0 := by
  induction e with
  | var i => cases i <;> simp [degree,diff] at *
  | rat => simp [diff]
  | add a b l r | sub a b l r | mul a b l r =>
    rw [degree] at h
    have ha : degree a = 0 := by omega
    have hb : degree b = 0 := by omega
    simp [diff,ha,l ha,r hb]

theorem hasDerivAt (e : Expr (Option α)) (x : α → ℝ) (t : ℝ) :
    HasDerivAt (fun u => e.eval (above x u)) ((diff e).eval (above x t)) t := by
  induction e with
  | var i =>
    cases i with
    | none => simpa [diff] using (hasDerivAt_id' t)
    | some i => simpa [diff] using (hasDerivAt_const t (x i))
  | rat q => simpa [diff] using (hasDerivAt_const t (q:ℝ))
  | add a b l r => exact l.add r
  | sub a b l r => exact l.sub r
  | mul a b l r =>
    have h := l.mul r
    rw [diff]
    split_ifs with ha hb
    · rw [diff_constant _ ha,zero_mul,zero_add] at h
      exact h
    · rw [diff_constant _ hb,mul_zero,add_zero] at h
      exact h
    exact h

theorem mem_derivatives (n : ℕ) (e : Expr (Option α)) : e ∈ derivatives n e := by
  cases n <;> simp [derivatives]

private theorem split_append {X : Type} {a b l r : List X} {e : X}
    (h : a ++ b = l ++ e :: r) :
    (∃ r', a = l ++ e :: r') ∨ (∃ l', b = l' ++ e :: r ∧ l = a ++ l') := by
  induction a generalizing l with
  | nil => exact Or.inr ⟨l,h,rfl⟩
  | cons x a ih =>
    cases l with
    | nil =>
      obtain ⟨rfl,_⟩ := List.cons.inj h
      exact Or.inl ⟨a,rfl⟩
    | cons y l =>
      obtain ⟨rfl,H⟩ := List.cons.inj h
      rcases ih H with ⟨u,eq⟩ | ⟨v,eq,hl⟩
      · exact Or.inl ⟨u,by rw [eq]; rfl⟩
      exact Or.inr ⟨v,eq,by rw [hl]; rfl⟩

def Ready (es : List (Expr (Option α))) : Prop :=
  ∀ l e r, es = l ++ e :: r → (∀ z, (diff e).eval z = 0) ∨ diff e ∈ l

theorem Ready.append {a b : List (Expr (Option α))} (ha : Ready a) (hb : Ready b) :
    Ready (a ++ b) := by
  intro l e r h
  rcases split_append h with ⟨v,eq⟩ | ⟨u,eq,rfl⟩
  · exact ha _ _ _ eq
  exact (hb _ _ _ eq).imp_right (fun hm => List.mem_append.mpr (Or.inr hm))

theorem ready_derivatives (n : ℕ) (e : Expr (Option α)) (h : degree e ≤ n) :
    Ready (derivatives n e) := by
  induction n generalizing e with
  | zero =>
    intro l f r eq
    cases l with
    | nil =>
      have he : e = f := (List.cons.inj eq).1
      rw [← he]
      exact Or.inl (diff_constant _ (Nat.eq_zero_of_le_zero h))
    | cons => simp [derivatives] at eq
  | succ n ih =>
    intro l f r eq
    rw [derivatives] at eq
    rcases split_append eq with ⟨v,hv⟩ | ⟨u,hu,rfl⟩
    · exact ih (diff e) ((diff_degree _).trans (by omega)) _ _ _ hv
    cases u with
    | nil =>
      have he : e = f := (List.cons.inj hu).1
      rw [← he,List.append_nil]
      exact Or.inr (mem_derivatives _ _)
    | cons => simp at hu

theorem tower_ready (f : Formula (Option α)) : Ready (tower f) := by
  induction f with
  | top | bot => intro l e r h; simp [tower] at h
  | lt | le | eq => exact ready_derivatives _ _ le_rfl
  | and _ _ h k | or _ _ h k => exact h.append k
  | not _ h => exact h

theorem tower_diff (f : Formula (Option α)) {l r : List (Expr (Option α))} {e}
    (h : tower f = l ++ e :: r) {z w} (hs : signs l z = signs l w) :
    sign ((diff e).eval z) = sign ((diff e).eval w) := by
  rcases tower_ready f _ _ _ h with he|he
  · rw [he,he]
  exact signs_eq_iff.mp hs _ he

theorem sign_agree {x y : ℝ} (h : sign x = sign y) :
    (x < 0 ↔ y < 0) ∧ (x ≤ 0 ↔ y ≤ 0) ∧ (x = 0 ↔ y = 0) := by
  unfold sign at h
  split_ifs at h <;> norm_num at h
  all_goals refine ⟨?_,?_,?_⟩ <;> constructor <;> intro <;> linarith

theorem tower_iff (f : Formula (Option α)) {z w : Option α → ℝ}
    (h : signs (tower f) z = signs (tower f) w) : f.Holds z ↔ f.Holds w := by
  rw [signs_eq_iff] at h
  induction f with
  | top | bot => exact Iff.rfl
  | lt a b | le a b | eq a b =>
    have s := sign_agree (h (.sub a b) (mem_derivatives _ _))
    simp only [Expr.eval,sub_neg,sub_nonpos,sub_eq_zero] at s
    first | exact s.1 | exact s.2.1 | exact s.2.2
  | and f g l r | or f g l r =>
    have hl := l (fun e he => h e (List.mem_append.mpr (Or.inl he)))
    have hr := r (fun e he => h e (List.mem_append.mpr (Or.inr he)))
    simp only [Formula.Holds,hl,hr]
  | not f ih => exact not_congr (ih h)

assert_kernel_only diff_degree
assert_kernel_only hasDerivAt
assert_kernel_only tower_ready
assert_kernel_only tower_diff
assert_kernel_only tower_iff

end TetraStereo.Combinatorics.Universal.Cell
