import TetraStereo.Replication.FiberDual
import TetraStereo.Replication.MarginEntropy

/-!
# A protected mixture from a single integer layer

The winner may depend on the word. Its required buffer scales with its
own score range. Rounding and separation then give one protected mixture.
-/
noncomputable section
namespace Replication.Joint
open Finset Real Fiber

variable {I J E : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [Fintype E] [Nonempty E]

def Price (m d : ℕ) (a C : ℝ) : Prop :=
  log m + (d : ℝ) * log (cosh a) + a * √(d : ℝ) ≤ 4 * a * C

def Ranges (F : I → J → ℝ) (y : J → ℝ) (R : I → ℝ) : Prop :=
  ∀ i j k, (F i j - y j) - (F i k - y k) ≤ R i

def Layer (F : I → J → ℝ) (y : J → ℝ) (N : ℕ) (b : I → ℝ) : Prop :=
  ∀ p : J → ℕ, ∑ j, p j = N →
    ∃ i, value (fun j => p j) y + b i ≤ value (fun j => p j) (F i)

variable {F : I → J → ℝ} {y : J → ℝ} {R b : I → ℝ} {a C r : ℝ} {N : ℕ}

omit [Fintype I] [Nonempty I] [Fintype J] in
theorem normalize (h : Ranges F y R) :
    ∃ v : I → J → ℝ, Margin.UnitRange v ∧ ∃ c : I → ℝ, ∀ i j,
      F i j - y j = R i * v i j + c i := by
  obtain ⟨l⟩ := ‹Nonempty J›
  let v (i : I) (j : J) := (F i j - y j) / R i
  have nn (i) : 0 ≤ R i := by simpa using h i l l
  refine ⟨v, fun i j k => ?_, fun i => if R i = 0 then F i l - y l else 0, fun i j => ?_⟩
  · rcases (nn i).eq_or_lt with hi | hi
    · simp [v, ← hi]
    · unfold v
      rw [← sub_div, div_le_iff₀ hi, one_mul]
      exact h i j k
  · dsimp only
    split
    · rename_i he
      rw [he, zero_mul, zero_add]
      linarith [h i l j, h i j l]
    · rename_i he
      unfold v
      rw [mul_div_cancel₀ _ he, add_zero]

omit [Fintype I] [Nonempty I] [Nonempty J] in
lemma shift_error {v : I → J → ℝ} {c : I → ℝ}
    (eq : ∀ i j, F i j - y j = R i * v i j + c i) (i : I)
    {p w : J → ℝ} (hp : ∑ j, p j = N) (hw : ∑ j, w j = 1) :
    value p (F i) - value p y - N * (value w (F i) - value w y) =
      R i * ∑ j, v i j * (p j - N*w j) := by
  have val (z : J → ℝ) : value z (F i) - value z y =
      R i * (∑ j, v i j * z j) + c i * ∑ j, z j := by
    simp only [value, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [← mul_sub, eq]; ring
  rw [val, val, hp, hw]
  simp only [mul_sub, mul_left_comm (v i _) (N : ℝ), sum_sub_distrib, ← mul_sum]
  ring

theorem frequency (ha : 0 < a) (price : Price (Fintype.card I) (Fintype.card J) a C)
    (range : Ranges F y R) (data : Layer F y N b) {w : J → ℝ}
    (hw : ∀ j, 0 ≤ w j) (total : ∑ j, w j = 1) :
    ∃ i, b i - R i * C ≤ N * (value w (F i) - value w y) := by
  obtain ⟨v,hv,c,eq⟩ := normalize range
  obtain ⟨p,hp,h⟩ := Margin.simultaneous hv ha N w hw total
  obtain ⟨i, hi⟩ := data p hp
  have le := le_of_mul_le_mul_left ((h i).trans price) (by linarith : 0 < 4*a)
  have pos : 0 ≤ R i := by
    obtain ⟨j⟩ := ‹Nonempty J›
    simpa using range i j j
  have hp' : ∑ j, (p j : ℝ) = N := by exact_mod_cast hp
  exact ⟨i, by linarith only [shift_error eq i hp' total, hi, mul_le_mul_of_nonneg_left le pos]⟩

/-- Exact layer only. Each row gets its own allowance. -/
theorem mixture (ha : 0 < a) (price : Price (Fintype.card I) (Fintype.card J) a C)
    (range : Ranges F y R) (data : Layer F y N b) (hN : 0 < N) :
    ∃ p ∈ stdSimplex ℝ I, y ≤ mean (fun i j => F i j - (b i - R i * C) / N) p := by
  apply (support_iff _ _).mpr
  intro z hz
  by_cases h : ∃ j, 0 < z j
  · obtain ⟨l,hl⟩ := h
    let S := ∑ j, z j
    have hs : 0 < S := sum_pos' (fun j _ => hz j) ⟨l, mem_univ _, hl⟩
    let w := fun j => z j / S
    have hw : ∑ j, w j = 1 := by
      unfold w
      simp_rw [div_eq_mul_inv, ← sum_mul, ← div_eq_mul_inv]
      exact div_self hs.ne'
    obtain ⟨i, hi⟩ := frequency ha price range data (fun j => div_nonneg (hz j) hs.le) hw
    have vn (t : J → ℝ) : value w t = value z t / S := by
      simp only [w, value, div_eq_mul_inv, sum_mul, mul_right_comm _ S⁻¹]
    have vv : (b i - R i * C) / N ≤ value w (F i) - value w y :=
      (div_le_iff₀' (Nat.cast_pos.mpr hN)).mpr hi
    rw [vn, vn, ← sub_div] at vv
    have hh := (le_div_iff₀ hs).mp vv
    apply le_trans _ (value_le _ z i)
    simp only [value, mul_sub, sum_sub_distrib, ← sum_mul]
    unfold value S at hh
    linarith
  · push Not at h
    have he : ∀ j, z j = 0 := fun j => le_antisymm (h j) (hz j)
    obtain ⟨i⟩ := ‹Nonempty I›
    apply le_trans _ (value_le _ z i)
    simp [value, he]

variable (d : Moves I E)

/-- The surplus is computed using the same free weights that determine
the protected center. -/
theorem protected_surplus (ha : 0 < a) (price : Price (Fintype.card I) (Fintype.card J) a C)
    (range : Ranges (d.table F r) y R) (data : Layer (d.table F r) y N b)
    (hN : 0 < N) (hr : 0 ≤ r) (cap : r * d.mass ≤ 1) :
    ∃ w ∈ stdSimplex ℝ I, d.Safe F
      (fun j => y j + ∑ i, w i * ((b i - R i*C)/N)) r (d.center r w) := by
  obtain ⟨w,hw,bound⟩ := mixture ha price range data hN
  obtain ⟨hp, low⟩ := d.center_ok hr cap hw
  refine ⟨w,hw,(d.safe_iff F hr).mpr ⟨hp,low,fun j => ?_⟩⟩
  apply le_sub_iff_add_le.mp
  rw [← d.mean_table F hw]
  have h := bound j
  simp only [mean, mul_sub, sum_sub_distrib] at h
  exact le_sub_iff_add_le.mp h

theorem certificate (ha : 0 < a) (price : Price (Fintype.card I) (Fintype.card J) a C)
    (range : Ranges (d.table F r) y R)
    (data : Layer (d.table F r) y N (fun i => R i*C))
    (hN : 0 < N) (hr : 0 ≤ r) (cap : r * d.mass ≤ 1) :
    ∃ p, d.Safe F y r p := by
  obtain ⟨w,_,safe⟩ := protected_surplus d ha price range data hN hr cap
  exact ⟨d.center r w, by simpa using safe⟩

#print axioms normalize
#print axioms frequency
#print axioms mixture
#print axioms protected_surplus
#print axioms certificate
end Replication.Joint
