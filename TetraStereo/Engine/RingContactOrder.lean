import TetraStereo.Engine.RingContactRange

/-!
# Premeasurement ordering for a population query

A contact separates p and q when no one reading is compatible with both.
We compare all such pairs, with independently specified symmetric errors.
Either direction of signal change is allowed.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactOrder
open RingContactRange
noncomputable section

structure Test where
  r : Profile
  e : ℝ
  err : 0 ≤ e

def Test.left (t : Test) := t.r.u0 - t.r.l0 + 2*t.e
def Test.right (t : Test) := t.r.u1 - t.r.l1 + 2*t.e
def Test.gap (t : Test) := max (t.r.l1-t.r.u0) (t.r.l0-t.r.u1) - 2*t.e

theorem widths (t : Test) : 0 ≤ t.left ∧ 0 ≤ t.right := by
  unfold Test.left Test.right
  constructor <;> linarith only [t.r.ok0,t.r.ok1,t.err]

variable {X : Type*} {J : X → Bool} {s : X → ℝ}

def shares (J : X → Bool) (s : X → ℝ) (e p q : ℝ) :=
  ∃ y, fits J s p (y-e) (y+e) ∧ fits J s q (y-e) (y+e)

theorem band_iff {r : Profile} (h : Exact J s r) (p a b : ℝ) (ok : a ≤ b) :
    fits J s p a b ↔ unit p ∧ r.lo p ≤ b ∧ a ≤ r.hi p := by
  constructor
  · rintro ⟨m,hm,l,u⟩
    obtain ⟨hp,l',u'⟩ := (exact_iff h).mp hm
    exact ⟨hp,l'.trans u,l.trans u'⟩
  · rintro ⟨hp,l,u⟩
    exact ⟨max a (r.lo p),(exact_iff h).mpr
      ⟨hp,le_max_right _ _,max_le u (ordered r hp)⟩,le_max_left _ _,max_le ok l⟩

def overlap (t : Test) (p q : ℝ) : Prop :=
  (q-p)*t.gap ≤ (1-q)*t.left + p*t.right

theorem collision {t : Test} (h : Exact J s t.r) {p q : ℝ}
    (hp : unit p) (hq : unit q) (hpq : p ≤ q) :
    shares J s t.e p q ↔ overlap t p q := by
  have alg : overlap t p q ↔
      t.r.lo q ≤ t.r.hi p + 2*t.e ∧ t.r.lo p ≤ t.r.hi q + 2*t.e := by
    unfold overlap Test.gap Test.left Test.right Profile.lo Profile.hi seg
    rw [mul_sub, mul_max_of_nonneg _ _ (sub_nonneg.mpr hpq),sub_le_iff_le_add, max_le_iff]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]
  rw [alg]
  have ok (y : ℝ) : y-t.e ≤ y+t.e := by linarith only [t.err]
  constructor
  · rintro ⟨y,h₁,h₂⟩
    obtain ⟨_,a,b⟩ := (band_iff h p _ _ (ok y)).mp h₁
    obtain ⟨_,c,d⟩ := (band_iff h q _ _ (ok y)).mp h₂
    constructor <;> linarith
  · rintro ⟨a,b⟩
    let y := max (t.r.lo p) (t.r.lo q) - t.e
    have pl := le_max_left (t.r.lo p) (t.r.lo q)
    have ql := le_max_right (t.r.lo p) (t.r.lo q)
    have pu : max (t.r.lo p) (t.r.lo q) ≤ t.r.hi p + 2*t.e :=
      max_le (by linarith only [ordered t.r hp, t.err]) a
    have qu : max (t.r.lo p) (t.r.lo q) ≤ t.r.hi q + 2*t.e :=
      max_le b (by linarith only [ordered t.r hq, t.err])
    exact ⟨y,(band_iff h p _ _ (ok y)).mpr ⟨hp,by unfold y; linarith,by unfold y; linarith⟩,
      (band_iff h q _ _ (ok y)).mpr ⟨hq,by unfold y; linarith,by unfold y; linarith⟩⟩

/-- Every population pair separated by S is separated by L. -/
def Dominates (L S : Test) : Prop :=
  ∀ p q, unit p → unit q → p ≤ q → overlap L p q → overlap S p q

def Better (L S : Test) : Prop := Dominates L S ∧ ¬ Dominates S L

def criterion (L S : Test) : Prop :=
  S.gap ≤ 0 ∨ (0 < L.gap ∧
    L.left * S.gap ≤ S.left * L.gap ∧ L.right * S.gap ≤ S.right * L.gap)

theorem blind {t : Test} (h : t.gap ≤ 0) {p q : ℝ}
    (hp : unit p) (hq : unit q) (pq : p ≤ q) : overlap t p q := by
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr pq) h)
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) (widths t).1)
      (mul_nonneg hp.1 (widths t).2))

def threshold (w g : ℝ) := w/(w+g)

theorem threshold_laws {w g : ℝ} (a : 0 ≤ w) (b : 0 < g) :
    unit (threshold w g) ∧ threshold w g * g = (1-threshold w g)*w := by
  have pos := add_pos_of_nonneg_of_pos a b
  exact ⟨⟨div_nonneg a pos.le,(div_le_one pos).mpr (le_add_of_nonneg_right b.le)⟩,
    by unfold threshold; linarith only [div_mul_cancel₀ w pos.ne']⟩

/-- The two boundary tests capture every pair, including contacts
whose direction of change is opposite to each other. -/
theorem order_iff (L S : Test) : Dominates L S ↔ criterion L S := by
  constructor
  · intro h
    rcases le_or_gt S.gap 0 with hs|hs
    · exact Or.inl hs
    right
    have hl : 0 < L.gap := by
      by_contra! bad
      have z : unit 0 := ⟨le_rfl,zero_le_one⟩
      have o : unit 1 := ⟨zero_le_one,le_rfl⟩
      have q := h 0 1 z o zero_le_one (blind bad z o zero_le_one)
      unfold overlap at q
      linarith
    refine ⟨hl,?_,?_⟩
    · obtain ⟨u,e⟩ := threshold_laws (widths L).1 hl
      have z := h 0 _ ⟨le_rfl,zero_le_one⟩ u u.1 (by unfold overlap; linarith only [e])
      unfold overlap threshold at z
      have a : L.left/(L.left+L.gap) * (S.gap+S.left) ≤ S.left := by linarith only [z]
      rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos_of_nonneg_of_pos (widths L).1 hl)] at a
      linarith only [a]
    · obtain ⟨u,e⟩ := threshold_laws (widths L).2 hl
      have v : unit (1-threshold L.right L.gap) :=
        ⟨sub_nonneg.mpr u.2,sub_le_self _ u.1⟩
      have z := h _ 1 v ⟨zero_le_one,le_rfl⟩ v.2 (by unfold overlap; linarith only [e])
      unfold overlap threshold at z
      have a : L.right/(L.right+L.gap) * (S.gap+S.right) ≤ S.right := by linarith only [z]
      rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos_of_nonneg_of_pos (widths L).2 hl)] at a
      linarith only [a]
  · intro c p q hp hq pq z
    rcases le_or_gt S.gap 0 with hs|hs
    · exact blind hs hp hq pq
    obtain ⟨hl,a,b⟩ := c.resolve_left (not_le.mpr hs)
    unfold overlap at z ⊢
    apply (mul_le_mul_iff_left₀ hl).mp
    linarith only [mul_le_mul_of_nonneg_right z hs.le,
      mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hq.2),mul_le_mul_of_nonneg_left b hp.1]

theorem better_iff (L S : Test) :
    Better L S ↔ criterion L S ∧ ¬ criterion S L := by
  rw [Better,order_iff,order_iff]

/-- Comparison stated directly in terms of the two ensemble experiments. -/
theorem universal {L S : Test} {l s : X → ℝ} (hl : Exact J l L.r) (hs : Exact J s S.r) :
    (∀ p q, unit p → unit q → p ≤ q →
      shares J l L.e p q → shares J s S.e p q) ↔ criterion L S := by
  rw [← order_iff]
  unfold Dominates
  exact forall_congr' fun p => forall_congr' fun q => forall_congr' fun hp =>
    forall_congr' fun hq => forall_congr' fun pq =>
      imp_congr (collision hl hp hq pq) (collision hs hp hq pq)

/-- Exact comparison of the two normalized widths, when both gaps are positive. -/
theorem ratio_iff {L S : Test} (hl : 0 < L.gap) (hs : 0 < S.gap) :
    Better L S ↔
    L.left/L.gap ≤ S.left/S.gap ∧ L.right/L.gap ≤ S.right/S.gap ∧
    (L.left/L.gap < S.left/S.gap ∨ L.right/L.gap < S.right/S.gap) := by
  rw [better_iff]
  simp only [criterion,not_le.mpr hs,not_le.mpr hl,hl,hs,false_or,true_and,
    div_le_div_iff₀ hl hs,div_lt_div_iff₀ hl hs]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨a,b,or_iff_not_imp_left.mpr fun h => lt_of_not_ge fun d =>
      c ⟨le_of_not_gt h,d⟩⟩
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a,b⟩,fun h => c.elim (not_lt.mpr h.1) (not_lt.mpr h.2)⟩

/-- Strict preference expressed entirely through the original experiments,
without any reference to signal direction or to ring graph topology. -/
theorem strict_universal {L S : Test} {l s : X → ℝ} (hl : Exact J l L.r) (hs : Exact J s S.r) :
    ((∀ p q, unit p → unit q → p ≤ q → shares J l L.e p q → shares J s S.e p q) ∧
      ∃ p q, unit p ∧ unit q ∧ p ≤ q ∧ shares J s S.e p q ∧ ¬ shares J l L.e p q) ↔
    Better L S := by
  rw [better_iff,← universal hl hs,← universal hs hl]
  push Not
  rfl

assert_kernel_only ratio_iff
assert_kernel_only strict_universal
assert_kernel_only widths
assert_kernel_only band_iff
assert_kernel_only collision
assert_kernel_only blind
assert_kernel_only threshold_laws
assert_kernel_only order_iff
assert_kernel_only better_iff
assert_kernel_only universal
end
end TetraStereo.Engine.RingContactOrder
