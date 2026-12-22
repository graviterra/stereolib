import TetraStereo.Gaussian.ShearStrip

/-!
# Graviterra — all real weighted signed readings fit the boundary argument

The bit with greatest absolute weight is placed first. Its orientation absorbs
the sign, and the remaining two weights have combined oscillation bounded by
twice the dominant step. No discreteness or nondegeneracy is imposed.
-/

noncomputable section
namespace Graviterra.Shear

def signed (a : ℝ) (x : Bool) : ℝ := if x then a else -a

def triple (a b c : ℝ) (x : Site) : ℝ :=
  signed a x.1 + signed b x.2.1 + signed c x.2.2

lemma signed_osc (a : ℝ) (x y : Bool) : signed a x ≤ signed a y + 2*|a| := by
  cases x <;> cases y <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true] <;>
    linarith only [le_abs_self a, neg_le_abs a]

def flipFirst : Site ≃ Site where
  toFun x := (!x.1, x.2)
  invFun x := (!x.1, x.2)
  left_inv x := by simp
  right_inv x := by simp

def swapFirst : Site ≃ Site where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def swapLast : Site ≃ Site where
  toFun x := (x.2.2,x.2.1,x.1)
  invFun x := (x.2.2,x.2.1,x.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem dominant (a b c : ℝ) (hb : |b| ≤ |a|) (hc : |c| ≤ |a|) :
    ∃ s : Score, ∀ x, s.site x = triple a b c x := by
  let e := if 0 ≤ a then Equiv.refl Site else flipFirst
  refine ⟨{ orient := e
            gap := 2*|a|
            rest := fun z => -|a| + signed b z.1 + signed c z.2
            nonneg := by positivity
            osc := ?_ }, ?_⟩
  · intro x y
    linarith only [hb, hc, signed_osc b x.1 y.1, signed_osc c x.2 y.2]
  intro x
  rcases x with ⟨(_|_),v,w⟩ <;> by_cases h : 0 ≤ a
  · simp [e, h, Score.site, triple, signed, abs_of_nonneg h]
  · simp [e, h, Score.site, triple, signed, flipFirst, abs_of_neg (lt_of_not_ge h)]
    ring
  · simp [e, h, Score.site, triple, signed, abs_of_nonneg h]
    ring
  · simp [e, h, Score.site, triple, signed, flipFirst, abs_of_neg (lt_of_not_ge h)]

def prelabel (s : Score) (e : Site ≃ Site) : Score :=
  { s with orient := e.trans s.orient }

theorem weighted_exists (a b c : ℝ) :
    ∃ s : Score, ∀ x, s.site x = triple a b c x := by
  have tab : |b| ≤ |a| ∧ |c| ≤ |a| ∨ |a| ≤ |b| ∧ |c| ≤ |b| ∨
      |a| ≤ |c| ∧ |b| ≤ |c| := by
    rcases le_total |b| |a| with h | h
    · rcases le_total |c| |a| with k | k
      · exact .inl ⟨h,k⟩
      · exact .inr (.inr ⟨k,h.trans k⟩)
    rcases le_total |c| |b| with k | k
    · exact .inr (.inl ⟨h,k⟩)
    · exact .inr (.inr ⟨h.trans k,k⟩)
  rcases tab with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · exact dominant _ _ _ h k
  · obtain ⟨s,hs⟩ := dominant b a c h k
    refine ⟨prelabel s swapFirst, fun x => ?_⟩
    change s.site (swapFirst x) = _
    rw [hs]
    simp [triple, swapFirst, add_comm]
  · obtain ⟨s,hs⟩ := dominant c b a k h
    refine ⟨prelabel s swapLast, fun x => ?_⟩
    change s.site (swapLast x) = _
    rw [hs]
    simp [triple, swapLast, add_comm, add_assoc]

def weighted (a b c : ℝ) : Score := (weighted_exists a b c).choose

@[simp] theorem weighted_site (a b c : ℝ) (x : Site) :
    (weighted a b c).site x = triple a b c x :=
  (weighted_exists a b c).choose_spec x

/-- Centered signed scores. Division by √m can instead be absorbed into
the weights or threshold. -/
theorem weighted_sum {m : ℕ} (a b c : ℝ) (w : Word m) :
    (weighted a b c).value w = ∑ i, triple a b c (w i) := by
  simp [Score.value]

#print axioms weighted_exists
#print axioms weighted_sum

end Graviterra.Shear
end
