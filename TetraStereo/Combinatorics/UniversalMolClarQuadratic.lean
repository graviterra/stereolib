import TetraStereo.Combinatorics.UniversalMolClarStretch

/-! # A quadratic obstruction to false phase choices -/
namespace TetraStereo.Clar.Comparison
open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

theorem two_scales {A : ℝ} (nonzero : A ≠ 0) (B C : ℝ) :
    ∃ S : Finset ℝ, S.card ≤ 2 ∧ ∀ t : ℝ,
      A * (t-1)^2 + B * (t-1) + C = 0 → t ∈ S := by
  by_cases h : ∃ s : ℝ, A * (s-1)^2 + B * (s-1) + C = 0
  · obtain ⟨s,e⟩ := h
    refine ⟨{s,2-s-B/A},card_le_two,fun t w => ?_⟩
    simp only [mem_insert,mem_singleton]
    by_cases f : t = s
    · exact .inl f
    have k : (t-s) * (A * (t+s-2) + B) = 0 := by
      linear_combination w - e
    have d := (mul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr f)
    right
    rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,div_eq_iff nonzero]
    linarith
  exact ⟨∅,by simp,fun t w => (h ⟨t,w⟩).elim⟩

def mixed (x y : ℂ) := 2 * (x * conj y).re

theorem expand (x y : ℂ) (t : ℝ) :
    Complex.normSq (x + (t-1:ℂ) * y) =
      Complex.normSq y * (t-1)^2 + mixed x y * (t-1) + Complex.normSq x := by
  rw [← ofReal_one,← ofReal_sub,normSq_add]
  simp [normSq_apply,mixed,mul_re,mul_im]
  ring

variable {D : Type*} [Fintype D] {a b : D → ℂ} {T : Finset (D × D)} {i j : D}


/-- Incidence rows with overlap on each pair. The coordinates
need not be orthogonal or normalized, and rows may repeat. -/
structure Rows (D Ω : Type*) where
  hit : Ω → D → Bool
  overlap : ∀ i j, ∃ z, hit z i = true ∧ hit z j = true

def together (i j : D) (a : D → ℂ) := Complex.normSq (a i + a j)

variable {Ω : Type*} [Fintype Ω] (Q : Rows D Ω)

def keep (z : Ω) (a : D → ℂ) : D → ℂ := fun k => if Q.hit z k then a k else 0
def total (a : D → ℂ) := ∑ z, Complex.normSq (∑ k, keep Q z a k)
def leading (i j : D) (a : D → ℂ) := ∑ z, together i j (keep Q z a)
def middle (i j : D) (a : D → ℂ) :=
  ∑ z, mixed (∑ k, keep Q z a k) (keep Q z a i + keep Q z a j)

theorem expansion (n : i ≠ j) (t : ℝ) (a : D → ℂ) :
    total Q (stretch i j t a) =
      leading Q i j a * (t-1)^2 + middle Q i j a * (t-1) + total Q a := by
  have e (z) : keep Q z (stretch i j t a) = stretch i j t (keep Q z a) := by
    funext k
    simp [keep,stretch,scale,mul_ite]
  simp only [total,e,stretch_sum n,expand,leading,middle,sum_add_distrib,sum_mul,together]

omit [Fintype D] in
theorem leading_ne (i j : D) (a b : D → ℂ)
    (h : ∀ k, Complex.normSq (a k) = Complex.normSq (b k))
    (d : together i j a ≠ together i j b) : leading Q i j a ≠ leading Q i j b := by
  let U := univ.filter fun z => Q.hit z i = true ∧ Q.hit z j = true
  obtain ⟨z,hz⟩ := Q.overlap i j
  have pos : (0:ℝ) < U.card := by
    exact_mod_cast card_pos.mpr (show U.Nonempty from ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩)
  have e : leading Q i j a - leading Q i j b =
      ∑ _z ∈ U, (together i j a - together i j b) := by
    rw [leading,leading,← sum_sub_distrib,sum_filter]
    apply sum_congr rfl
    intro w _
    cases e : Q.hit w i <;> cases f : Q.hit w j <;> simp [keep,together,e,f,h]
  rw [← sub_ne_zero,e,sum_const,nsmul_eq_mul]
  exact mul_ne_zero pos.ne' (sub_ne_zero.mpr d)

theorem cover (i j : D) (n : i ≠ j) (a b : D → ℂ) :
    ∃ S : Finset ℝ, S.card ≤ 2 ∧
      ∀ t, (∀ k, Complex.normSq (a k) = Complex.normSq (b k)) →
        together i j a ≠ together i j b →
        total Q (stretch i j t a) = total Q (stretch i j t b) → t ∈ S := by
  by_cases e : leading Q i j a = leading Q i j b
  · exact ⟨∅,by simp,fun _ f d => (leading_ne Q i j a b f d e).elim⟩
  obtain ⟨S,h,g⟩ := two_scales (sub_ne_zero.mpr e)
    (middle Q i j a - middle Q i j b) (total Q a - total Q b)
  refine ⟨S,h,fun t _ _ eq => g t ?_⟩
  rw [expansion Q n,expansion Q n] at eq
  linear_combination eq

def Bad (T : Finset (D × D)) (i j : D) (a : D → ℂ) :=
  ∃ b, Data T a b ∧ total Q a = total Q b ∧ together i j a ≠ together i j b

theorem homogeneous (u : ℂ) (a : D → ℂ) :
    total Q (u • a) = Complex.normSq u * total Q a := by
  have h (z k) : keep Q z (u • a) k = u * keep Q z a k := by
    simp [keep,mul_ite]
  simp only [total,h,← mul_sum,map_mul]

theorem total_smul {u : ℂ} (h : Complex.normSq u = 1) (a : D → ℂ) :
    total Q (u • a) = total Q a := by rw [homogeneous,h,one_mul]

omit [Fintype D] in
theorem together_smul {u : ℂ} (h : Complex.normSq u = 1) (a : D → ℂ) :
    together i j (u • a) = together i j a := by
  simp [together,← mul_add,h]

theorem anchor_bad {t : ℝ} (n : t ≠ 0) (f : Full a) (r : D)
    (bad : Bad Q T i j (stretch i j t a)) :
    ∃ b ∈ choices T r a, together i j a ≠ together i j b ∧
      total Q (stretch i j t a) = total Q (stretch i j t b) := by
  obtain ⟨c,d,h,g⟩ := bad
  obtain ⟨u,hu,hb⟩ := root_unit (d.pull n) (f r)
  refine ⟨_,hb,?_,?_⟩
  · rw [together_smul hu]
    intro e
    apply g
    conv_rhs => rw [← stretch_cancel i j n c]
    simp only [together,stretch_pair,normSq_mul] at e ⊢
    rw [e]
  · rw [stretch_smul,stretch_cancel i j n,total_smul Q hu,h]

assert_kernel_only cover
assert_kernel_only anchor_bad
end
end TetraStereo.Clar.Comparison
