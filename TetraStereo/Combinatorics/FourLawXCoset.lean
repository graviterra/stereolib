import TetraStereo.Combinatorics.FourLawXClass

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

/-- A translated multiplicative coset, with the center bit arbitrary. -/
def Coset (x : Word p) (c r : ZMod p) (H : Subgroup (Dir p)) :=
  ∀ i, i ≠ c → (x i = true ↔ ∃ u : H, c+r*u.val.val = i)

variable {c r : ZMod p} {H : Subgroup (Dir p)}

theorem dilation (h : Coset x c r H) (u : H) (i : ZMod p) :
    x (c+i*u.val.val) = x (c+i) := by
  by_cases z : i = 0
  · simp [z]
  have nz : i * u.val.val ≠ 0 := mul_ne_zero z u.val.ne_zero
  apply Bool.eq_iff_iff.mpr
  rw [h _ (by simpa using nz),h _ (by simpa using z)]
  constructor
  · rintro ⟨v,e⟩
    refine ⟨v*u⁻¹,?_⟩
    apply congrArg (c+·)
    apply mul_right_cancel₀ u.val.ne_zero
    rw [mul_assoc,← add_left_cancel e]
    change r * ((v.val * u.val⁻¹).val * u.val.val) = r * v.val.val
    rw [← Units.val_mul,inv_mul_cancel_right]
  rintro ⟨v,e⟩
  exact ⟨v*u,by rw [← add_left_cancel e];simp [Units.val_mul,mul_assoc]⟩

theorem centered (h : Coset x c r H) (lo : 4 ≤ (ones x).card) :
    Periodic (origin x c) := by
  have g : ∃ u : H, u.val.val ≠ 1 := by
    by_contra! nope
    have sub : ones x ⊆ {c,c+r} := by
      intro i hi
      by_cases z : i = c
      · simp [z]
      obtain ⟨u,e⟩ := (h i z).mp (mem_filter.mp hi).2
      rw [nope u,mul_one] at e
      simp [e]
    have l := (card_le_card sub).trans card_le_two
    omega
  obtain ⟨u,hu⟩ := g
  exact ⟨_,u.val.ne_zero,hu,by funext i;simpa [origin,rotate,step] using dilation h u i⟩

theorem coset_class (h : Coset x c r H) (lo : 4 ≤ (ones x).card) : SingleClass x := by
  intro a ha b hb na nb
  have ac : a ≠ c := by rintro rfl;exact na (centered h lo)
  have bc : b ≠ c := by rintro rfl;exact nb (centered h lo)
  obtain ⟨u,rfl⟩ := (h a ac).mp (mem_filter.mp ha).2
  obtain ⟨v,rfl⟩ := (h b bc).mp (mem_filter.mp hb).2
  let w : H := v⁻¹*u
  refine ⟨_,w.val.ne_zero,?_⟩
  funext i
  have e : v.val.val * w.val.val = u.val.val := by
    change v.val.val * (v⁻¹ * u).val.val = _
    change v.val.val * (v.val⁻¹ * u.val).val = _
    rw [← Units.val_mul,mul_inv_cancel_left]
  have g := dilation h w (r*v.val.val+i)
  rw [add_mul,mul_assoc r,e,← add_assoc,← add_assoc] at g
  simpa [rotate,origin,step] using g

assert_kernel_only coset_class

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
