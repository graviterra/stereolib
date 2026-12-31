import TetraStereo.KernelOnly
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# From arbitrary placements to two conditional signal ranges

A state contains the whole admissible realization. Its ring graph can be
arbitrary. The signal may be a calibrated contact or a sum computed within
one realization. The observable is its expectation under one population law.
No independent selection of coordinates from different placements is used.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactRange
noncomputable section

def seg (a b p : ℝ) := (1-p)*a + p*b
def unit (p : ℝ) := 0 ≤ p ∧ p ≤ 1

structure Profile where
  l0 : ℝ
  u0 : ℝ
  l1 : ℝ
  u1 : ℝ
  ok0 : l0 ≤ u0
  ok1 : l1 ≤ u1

def Profile.lo (r : Profile) := seg r.l0 r.l1
def Profile.hi (r : Profile) := seg r.u0 r.u1

theorem ordered (r : Profile) {p : ℝ} (h : unit p) : r.lo p ≤ r.hi p :=
  add_le_add (mul_le_mul_of_nonneg_left r.ok0 (sub_nonneg.mpr h.2))
    (mul_le_mul_of_nonneg_left r.ok1 h.1)

variable {X : Type*}
def bit (J : X → Bool) (x : X) : ℝ := if J x then 1 else 0

/-- Arbitrary finite probability measures, including repeated states. -/
def possible (J : X → Bool) (s : X → ℝ) (p m : ℝ) : Prop :=
  ∃ (n : ℕ) (x : Fin n → X) (w : Fin n → ℝ),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    ∑ i, w i * bit J (x i) = p ∧ ∑ i, w i * s (x i) = m

def fits (J : X → Bool) (s : X → ℝ) (p a b : ℝ) : Prop :=
  ∃ m, possible J s p m ∧ a ≤ m ∧ m ≤ b

/-- Four pure states give two weighted pairs bracketing the reading. -/
def bracket (J : X → Bool) (s : X → ℝ) (p m : ℝ) : Prop :=
  unit p ∧ ∃ a b c d, J a = false ∧ J b = true ∧ J c = false ∧ J d = true ∧
    seg (s a) (s b) p ≤ m ∧ m ≤ seg (s c) (s d) p

theorem interpolate {a b y : ℝ} (ha : a ≤ y) (hb : y ≤ b) :
    ∃ t, unit t ∧ seg a b t = y := by
  rcases (ha.trans hb).eq_or_lt with e|e
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by unfold seg; linarith⟩
  have h := sub_pos.mpr e
  refine ⟨(y-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr ha) h.le,
    (div_le_one h).mpr (by linarith)⟩,?_⟩
  unfold seg
  linarith only [div_mul_cancel₀ (y-a) h.ne']

theorem realizes {J : X → Bool} {s : X → ℝ} {p m : ℝ}
    (h : bracket J s p m) : possible J s p m := by
  obtain ⟨⟨hp,hp'⟩,a,b,c,d,ha,hb,hc,hd,l,u⟩ := h
  obtain ⟨t,⟨ht,ht'⟩,e⟩ := interpolate l u
  let x : Fin 4 → X := fun i => if i=0 then a else if i=1 then b else if i=2 then c else d
  let w : Fin 4 → ℝ := fun i =>
    if i=0 then (1-t)*(1-p) else if i=1 then (1-t)*p else if i=2 then t*(1-p) else t*p
  refine ⟨4,x,w,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hp')
    · exact mul_nonneg (sub_nonneg.mpr ht') hp
    · exact mul_nonneg ht (sub_nonneg.mpr hp')
    · exact mul_nonneg ht hp
  · rw [Fin.sum_univ_four]
    change (1-t)*(1-p)+(1-t)*p+t*(1-p)+t*p=1
    ring
  · rw [Fin.sum_univ_four]
    change (1-t)*(1-p)*bit J a+(1-t)*p*bit J b+t*(1-p)*bit J c+t*p*bit J d=p
    simp [bit,ha,hb,hc,hd]
    ring
  · rw [Fin.sum_univ_four]
    change (1-t)*(1-p)*s a+(1-t)*p*s b+t*(1-p)*s c+t*p*s d=m
    unfold seg at e
    linarith only [e]

theorem weighted {n : ℕ} (x : Fin n → X) (w : Fin n → ℝ) (J : X → Bool)
    (norm : ∑ i, w i = 1) (a b : ℝ) :
    ∑ i, w i * (if J (x i) then b else a) = seg a b (∑ i, w i * bit J (x i)) := by
  have f (i : Fin n) : w i * (if J (x i) then b else a) =
      w i * a + (w i * bit J (x i)) * (b-a) := by
    unfold bit
    split <;> ring
  simp only [f,Finset.sum_add_distrib,← Finset.sum_mul,norm,seg]
  ring

theorem population {n : ℕ} {x : Fin n → X} {w : Fin n → ℝ} {J : X → Bool}
    (hw : ∀ i, 0 ≤ w i) (norm : ∑ i, w i = 1) : unit (∑ i, w i * bit J (x i)) := by
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by unfold bit; split <;> norm_num)
  · apply le_trans _ norm.le
    apply Finset.sum_le_sum
    intro i _
    unfold bit
    split <;> simp [hw]

def Exact (J : X → Bool) (s : X → ℝ) (r : Profile) : Prop :=
  (∀ x, J x = false → r.l0 ≤ s x ∧ s x ≤ r.u0) ∧
  (∀ x, J x = true → r.l1 ≤ s x ∧ s x ≤ r.u1) ∧
  ∃ a b c d, J a = false ∧ J b = true ∧ J c = false ∧ J d = true ∧
    s a = r.l0 ∧ s b = r.l1 ∧ s c = r.u0 ∧ s d = r.u1

variable {J : X → Bool} {s : X → ℝ} {p m : ℝ} {r : Profile}

/-- Does not assume closed, bounded or finite state sets. -/
theorem possible_iff (zero : ∃ x, J x = false) (one : ∃ x, J x = true) :
    possible J s p m ↔ bracket J s p m := by
  classical
  refine ⟨?_,realizes⟩
  rintro ⟨n,x,w,hw,hn,rfl,rfl⟩
  obtain ⟨x₀,h₀⟩ := zero
  obtain ⟨x₁,h₁⟩ := one
  let xs := insert x₀ (insert x₁ (Finset.univ.image x))
  let A := xs.filter fun t => J t = false
  let B := xs.filter fun t => J t = true
  have fa : A.Nonempty := ⟨x₀, by simp [A,xs,h₀]⟩
  have fb : B.Nonempty := ⟨x₁, by simp [B,xs,h₁]⟩
  have hx (i) : x i ∈ xs := by
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_univ i)))
  obtain ⟨a,ha,la⟩ := A.exists_min_image s fa
  obtain ⟨b,hb,lb⟩ := B.exists_min_image s fb
  obtain ⟨c,hc,uc⟩ := A.exists_max_image s fa
  obtain ⟨d,hd,ud⟩ := B.exists_max_image s fb
  refine ⟨population hw hn,a,b,c,d,(Finset.mem_filter.mp ha).2,
    (Finset.mem_filter.mp hb).2,(Finset.mem_filter.mp hc).2,(Finset.mem_filter.mp hd).2,?_,?_⟩
  · rw [← weighted x w J hn]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    cases h : J (x i) with
    | false => exact la _ (Finset.mem_filter.mpr ⟨hx i,h⟩)
    | true => exact lb _ (Finset.mem_filter.mpr ⟨hx i,h⟩)
  · rw [← weighted x w J hn]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    cases h : J (x i) with
    | false => exact uc _ (Finset.mem_filter.mpr ⟨hx i,h⟩)
    | true => exact ud _ (Finset.mem_filter.mpr ⟨hx i,h⟩)

theorem exact_iff (h : Exact J s r) :
    possible J s p m ↔ unit p ∧ r.lo p ≤ m ∧ m ≤ r.hi p := by
  obtain ⟨h₀,h₁,a,b,c,d,i,j,k,l,ea,eb,ec,ed⟩ := h
  rw [possible_iff ⟨a,i⟩ ⟨b,j⟩]
  constructor
  · rintro ⟨hp,x,y,z,t,hx,hy,hz,ht,lo,hi⟩
    exact ⟨hp, le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (h₀ x hx).1 (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (h₁ y hy).1 hp.1)) lo, le_trans hi (add_le_add
      (mul_le_mul_of_nonneg_left (h₀ z hz).2 (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (h₁ t ht).2 hp.1))⟩
  · rintro ⟨hp,lo,hi⟩
    exact ⟨hp,a,b,c,d,i,j,k,l,by rw [ea,eb]; exact lo,by rw [ec,ed]; exact hi⟩

assert_kernel_only ordered
assert_kernel_only interpolate
assert_kernel_only realizes
assert_kernel_only weighted
assert_kernel_only population
assert_kernel_only possible_iff
assert_kernel_only exact_iff
end
end TetraStereo.Engine.RingContactRange
