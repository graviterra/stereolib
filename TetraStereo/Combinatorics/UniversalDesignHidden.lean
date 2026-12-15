import TetraStereo.Combinatorics.UniversalDesignGuard
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-!
# A universal test invisible at every rational manufacture

One additional independently varying length. Only its unique critical
slice can convey the original demand. The factor multiplying the final
polynomial is controlled by a private real, with no upper bound.
-/
noncomputable section
namespace TetraStereo.Combinatorics.Universal.Design.Hidden
open Corner Tolerance Polynomial

def gap (k : ℕ) (s : ℝ) := (4*s-5)^(2^k) - 2

theorem erase (k : ℕ) (s p : ℝ) :
    (∃ v : ℝ, (1 - v*gap k s)*p = 0) ↔ (gap k s = 0 → p = 0) := by
  constructor
  · rintro ⟨v,h⟩ e
    simpa only [e,mul_zero,sub_zero,one_mul] using h
  intro h
  by_cases e : gap k s = 0
  · exact ⟨0,by rw [h e,mul_zero]⟩
  exact ⟨(gap k s)⁻¹,by rw [inv_mul_cancel₀ e,sub_self,zero_mul]⟩

variable {k : ℕ}

theorem slice (hk : 0 < k) :
    ∃ s, middle s ∧ (minpoly ℚ s).natDegree = 2^k ∧
      ∀ t : ℝ, 5/4 ≤ t → (gap k t = 0 ↔ t = s) := by
  obtain ⟨a,lo,hi,eq,d,uniq⟩ := Degree.double hk
  refine ⟨a/4+5/4,⟨by linarith,by linarith⟩,?_,?_⟩
  · have ha : IsIntegral ℚ a := minpoly.ne_zero_iff.mp (by
      intro h; rw [h,natDegree_zero] at d; exact (by positivity : 0 < (2:ℕ)^k).ne d)
    have h := IsIntegrallyClosed.minpoly_smul (by norm_num : (1/4:ℚ) ≠ 0) ha
    rw [Algebra.smul_def,show algebraMap ℚ ℝ (1/4) * a = a/4 by norm_num; ring] at h
    have e := minpoly.add_algebraMap (a/4) (5/4:ℚ)
    rw [show algebraMap ℚ ℝ (5/4) = 5/4 by norm_num] at e
    rw [e,natDegree_comp,natDegree_X_sub_C,mul_one,h,natDegree_scaleRoots,d]
  intro t ht
  rw [gap,sub_eq_zero]
  constructor
  · intro e
    have ne : 4*t-5 ≠ 0 := by
      intro h
      rw [h,zero_pow (by positivity : (2:ℕ)^k ≠ 0)] at e
      norm_num at e
    linarith [uniq _ (lt_of_le_of_ne (by linarith : 0 ≤ 4*t-5) ne.symm) e]
  rintro rfl
  rwa [show 4*(a/4+5/4)-5 = a by ring]

theorem invisible (hk : 0 < k) (t : ℝ) (ht : 5/4 ≤ t)
    (d : (minpoly ℚ t).natDegree < 2^k) : gap k t ≠ 0 := by
  obtain ⟨s,_,deg,h⟩ := slice hk
  intro e
  rw [(h t ht).mp e,deg] at d
  exact lt_irrefl _ d

theorem rational (hk : 0 < k) (t : ℚ) (ht : 5/4 ≤ (t:ℝ)) : gap k t ≠ 0 := by
  apply invisible hk t ht
  rw [show (minpoly ℚ (t:ℝ)).natDegree = 1 from minpoly.natDegree_eq_one_iff.mpr ⟨t,rfl⟩]
  exact one_lt_pow₀ (by decide : (1:ℕ) < 2) hk.ne'

variable {P I J Z : Type}
def hide (k : ℕ) (base test : (P → ℝ) → Prop) (v : P ⊕ Unit → ℝ) :=
  let s := v (.inr ())
  5/4 ≤ s ∧ s ≤ 7/4 ∧ base (v ∘ Sum.inl) ∧ (gap k s = 0 → test (v ∘ Sum.inl))

theorem transfer (hk : 0 < k) (base test : (P → ℝ) → Prop) (ok : ∀ v, test v → base v) :
    (∃ c, Works (hide k base test) c (1/4)) ↔ ∃ c, Works test c (1/4) := by
  constructor
  · rintro ⟨c,h⟩
    have center : c (.inr ()) = 3/2 := by
      have a := h (fun i => c i - 1/4) (by intro i; rw [abs_le]; constructor <;> linarith)
      have b := h (fun i => c i + 1/4) (by intro i; rw [abs_le]; constructor <;> linarith)
      linarith [show 5/4 ≤ c (.inr ()) - 1/4 from a.1,
        show c (.inr ()) + 1/4 ≤ 7/4 from b.2.1]
    obtain ⟨s,hs,_,hit⟩ := slice hk
    refine ⟨c ∘ Sum.inl,fun u hu => ?_⟩
    have e := h (Sum.elim u (fun _ => s)) (by
      rintro (i|⟨⟩)
      · exact hu i
      change |s - c (.inr ())| ≤ 1/4
      rw [center,abs_le]
      constructor <;> linarith [hs.1,hs.2])
    exact e.2.2.2 ((hit _ hs.1.le).mpr rfl)
  rintro ⟨c,h⟩
  refine ⟨Sum.elim c (fun _ => 3/2),fun v hv => ?_⟩
  have q := h (v ∘ Sum.inl) (fun i => hv (.inl i))
  have w : |v (.inr ()) - 3/2| ≤ 1/4 := hv (.inr ())
  exact ⟨by linarith [abs_le.mp w],by linarith [abs_le.mp w],ok _ q,fun _ => q⟩

theorem alternation (hk : 0 < k) (φ : (I → ℝ) → (J → ℝ) → Z → Prop) :
    (∃ c, Works (hide k allowed (Corner.accepts φ)) c (1/4)) ↔ ∃ x, ∀ y, ∃ z, φ x y z :=
  (transfer hk _ _ (fun _ h => h.1)).trans (sharp φ)

assert_kernel_only erase
assert_kernel_only slice
assert_kernel_only invisible
assert_kernel_only rational
assert_kernel_only transfer
assert_kernel_only alternation

abbrev Triple := Pins Unit Empty ⊕ Unit
def single (k : ℕ) := hide k (allowed (I:=Unit) (J:=Empty))
  (Corner.accepts (fun _ _ (_ : Unit) => False))

/-- Exactly one point of a closed three-dimensional parameter box fails. -/
theorem single_hole (hk : 0 < k) :
    ∃ s, middle s ∧ (minpoly ℚ s).natDegree = 2^k ∧
    ∀ v : Triple → ℝ, (∀ i, |v i - 3/2| ≤ 1/4) →
      (¬single k v ↔ A (v ∘ Sum.inl) () = 7/4 ∧ B (v ∘ Sum.inl) () = 5/4 ∧
        v (.inr ()) = s) := by
  obtain ⟨s,hs,deg,e⟩ := slice hk
  refine ⟨s,hs,deg,fun v h => ?_⟩
  let w : Pins Unit Empty → ℝ := v ∘ Sum.inl
  have t := abs_le.mp (h (.inr ()))
  have lo : 5/4 ≤ v (.inr ()) := by linarith
  have hi : v (.inr ()) ≤ 7/4 := by linarith
  have a : |A w () - 3/2| ≤ 1/4 := h (.inl (.inl ()))
  have b : |B w () - 3/2| ≤ 1/4 := h (.inl (.inr (.inl ())))
  have ok : allowed w := by
    constructor
    · rintro ⟨⟩
      unfold twin
      repeat' first | constructor | linarith [abs_le.mp a,abs_le.mp b]
    exact fun j => nomatch j
  have sat : active w ↔ A w () = 7/4 ∧ B w () = 5/4 := by
    constructor
    · intro f
      constructor <;> linarith [abs_le.mp a,abs_le.mp b,f.1 ()]
    rintro ⟨x,y⟩
    refine ⟨?_,fun j => nomatch j⟩
    rintro ⟨⟩
    rw [x,y]
    norm_num
  change (¬(5/4 ≤ v (.inr ()) ∧ v (.inr ()) ≤ 7/4 ∧ allowed w ∧
    (gap k (v (.inr ())) = 0 → Corner.accepts (fun _ _ (_ : Unit) => False) w))) ↔
    A w () = 7/4 ∧ B w () = 5/4 ∧ v (.inr ()) = s
  rw [Corner.accepts,sat,e _ lo]
  simp only [lo,hi,ok,true_and,exists_false]
  tauto

assert_kernel_only single_hole
end TetraStereo.Combinatorics.Universal.Design.Hidden
