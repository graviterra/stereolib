import TetraStereo.Combinatorics.FourLawFreeRoots

/-! Interpolation in two exponent indices. Multiplying a weight by one
linear factor costs one order of the binomial tests. On a triangular
support this isolates each entry using fewer than n factors. -/

namespace TetraStereo.Four.Midpoint.Free
open Finset
noncomputable section
set_option maxHeartbeats 800000

variable {p n h : ℕ} [Fact p.Prime]

def alt (p m x : ℕ) : ZMod p := (m.choose x : ZMod p) * (-1 : ZMod p)^(m-x)

theorem alt_step (m x : ℕ) (t : ZMod p) :
    ((x : ZMod p) - t) * alt p m x =
      ((m : ZMod p) - t) * alt p m x + m * alt p (m-1) x := by
  cases m with
  | zero =>
    by_cases e : x = 0
    · simp [e]
    simp [alt,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero e)]
  | succ m =>
    rw [Nat.succ_sub_one]
    rcases lt_trichotomy x (m+1) with lt|eq|gt
    · have step := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_succ_eq m x)
      simp only [Nat.cast_mul,Nat.cast_sub lt.le] at step
      unfold alt
      rw [show m+1-x = m-x+1 by omega,pow_succ]
      linear_combination (-1 : ZMod p)^(m-x) * (-step)
    · simp [eq,alt]
    · simp [alt,Nat.choose_eq_zero_of_lt gt,Nat.choose_eq_zero_of_lt (show m < x by omega)]

def Vanish (D : ℕ → ℕ → ZMod p) (n : ℕ) : Prop :=
  ∀ i j, i+j<n → ∑ x ∈ range p, ∑ y ∈ range p,
    D x y * alt p (p-1-i) x * alt p (p-1-j) y = 0

variable {D : ℕ → ℕ → ZMod p}

theorem Vanish.left (v : Vanish D (n+1)) (t : ZMod p) :
    Vanish (fun x y => D x y * ((x : ZMod p)-t)) n := by
  intro i j lt
  have h := congrArg (fun z => ((↑(p-1-i) : ZMod p)-t)*z) (v i j (by omega))
  have k := congrArg (fun z => (↑(p-1-i) : ZMod p)*z) (v (i+1) j (by omega))
  have e := congrArg₂ (· + ·) h k
  simp only [mul_zero,add_zero,mul_sum,← sum_add_distrib] at e
  refine Eq.trans (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_) e
  dsimp
  rw [mul_assoc (D x y),alt_step,← Nat.sub_sub]
  ring

theorem Vanish.flip (v : Vanish D n) : Vanish (fun x y => D y x) n := by
  intro i j lt
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_) (v j i (by omega))
  ring

def kill (p h : ℕ) (A : Finset ℕ) (x : ℕ) : ZMod p :=
  ∏ a ∈ A, ((x : ZMod p) - ↑(h*a))

theorem Vanish.kill_left (h : ℕ) (A : Finset ℕ) (v : Vanish D n) (le : A.card ≤ n) :
    Vanish (fun x y => D x y * kill p h A x) (n-A.card) := by
  induction A using Finset.induction_on with
  | empty => simpa [kill] using v
  | @insert a A ha ih =>
    rw [card_insert_of_notMem ha] at le ⊢
    have w := ih (by omega)
    have w' : Vanish (fun x y => D x y * kill p h A x) (n-(A.card+1)+1) := by
      rwa [show n-(A.card+1)+1 = n-A.card by omega]
    have eq (x y) : D x y * kill p h (insert a A) x =
        D x y * kill p h A x * ((x : ZMod p) - ↑(h*a)) := by
      rw [kill,prod_insert ha,kill]
      ring
    simp only [eq]
    exact w'.left _

theorem small_cast {a b : ℕ} (ha : a < p) (hb : b < p) (e : (a : ZMod p) = b) :
    a = b := by
  simpa only [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using congrArg ZMod.val e

private theorem survives (sz : h*n = p-1) (hh : 0 < h) {a : ℕ} (_ha : a<n) :
    kill p h (Ioo a n) (h*a) ≠ 0 := by
  unfold kill
  apply prod_ne_zero_iff.mpr
  intro b hb
  obtain ⟨ab,lt⟩ := mem_Ioo.mp hb
  have l := Nat.mul_lt_mul_of_pos_left ab hh
  have m := Nat.mul_lt_mul_of_pos_left lt hh
  exact sub_ne_zero.mpr (fun eq => l.ne (small_cast (by omega) (by omega) eq))

private theorem killed {a b : ℕ} (lt : a<b) (hi : b<n) :
    kill p h (Ioo a n) (h*b) = 0 :=
  prod_eq_zero (mem_Ioo.mpr ⟨lt,hi⟩) (sub_self _)

/-- Signed binomial moments below degree n separate all entries on the
strict upper triangle of the h-spaced grid. -/
theorem triangle (sz : h*n = p-1) (hh : 0 < h) (v : Vanish D n)
    (support : ∀ x y, x<p → y<p → D x y ≠ 0 →
      h ∣ x ∧ h ∣ y ∧ x < p-1 ∧ y < p-1 ∧ p-1 < x+y) :
    ∀ x y, x<p → y<p → D x y = 0 := by
  suffices ∀ k x y : ℕ, x+y=k → x<p → y<p → D x y = 0 from fun x y => this _ x y rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x y eq hx hy
    by_contra ne
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,ha,hb,ab⟩ := support x y hx hy ne
    rw [← sz] at ha hb ab
    rw [← Nat.mul_add] at ab
    have an := Nat.lt_of_mul_lt_mul_left ha
    have bn := Nat.lt_of_mul_lt_mul_left hb
    have nab := Nat.lt_of_mul_lt_mul_left ab
    let A := Ioo a n
    let B := Ioo b n
    have few : A.card + B.card < n := by
      simp only [A,B,Nat.card_Ioo]
      omega
    have w := ((v.kill_left h A (by omega)).flip.kill_left h B (by omega)).flip
    have e := w 0 0 (by omega)
    simp only [Nat.sub_zero] at e
    have vanish_off (x y : ℕ) (lx : x<p) (ly : y<p)
        (diff : x ≠ h*a ∨ y ≠ h*b) :
        D x y * kill p h A x * kill p h B y = 0 := by
      by_cases z : D x y = 0
      · simp [z]
      obtain ⟨⟨c,rfl⟩,⟨d,rfl⟩,hc,hd,_⟩ := support x y lx ly z
      rw [← sz] at hc hd
      by_cases ac : a < c
      · rw [show kill p h A (h*c) = 0 from killed ac (Nat.lt_of_mul_lt_mul_left hc),
          mul_zero,zero_mul]
      by_cases bd : b < d
      · rw [show kill p h B (h*d) = 0 from killed bd (Nat.lt_of_mul_lt_mul_left hd),mul_zero]
      have le₁ := Nat.mul_le_mul_left h (le_of_not_gt ac)
      have le₂ := Nat.mul_le_mul_left h (le_of_not_gt bd)
      exact (z (ih _ (by omega) _ _ rfl lx ly)).elim
    rw [sum_eq_single_of_mem (h*a) (mem_range.mpr hx)] at e
    · rw [sum_eq_single_of_mem (h*b) (mem_range.mpr hy)] at e
      · have nz (x : ℕ) (lt : x<p) : alt p (p-1) x ≠ 0 :=
          mul_ne_zero (choose_ne (by omega) (by omega)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ne (survives sz hh an))
          (survives sz hh bn)) (nz _ hx)) (nz _ hy)) e
      · intro y ly yn
        rw [vanish_off _ _ hx (mem_range.mp ly) (.inr yn),zero_mul,zero_mul]
    · intro x lx xn
      refine sum_eq_zero fun y ly => ?_
      rw [vanish_off _ _ (mem_range.mp lx) (mem_range.mp ly) (.inl xn),zero_mul,zero_mul]

assert_kernel_only triangle
end
end TetraStereo.Four.Midpoint.Free
