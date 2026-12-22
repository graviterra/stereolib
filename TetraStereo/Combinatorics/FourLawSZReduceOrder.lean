import TetraStereo.Combinatorics.FourLawSZReduceRing

/-! Exact character orders at a generating traversal step. -/
namespace TetraStereo.Four.Law.Spectral.Reduction
noncomputable section
variable {p : ℕ} [Fact p.Prime]

/-- Specialization to the prime field detects triviality of the fundamental
character at an arbitrary step. -/
theorem mode_one_faithful (d : Additive (ZMod p)ˣ) :
    mode p 1 d = 1 ↔ d.toMul = 1 := by
  constructor
  · intro h
    have e : (⟨mode p 1 d,mode_mem 1 d⟩ : directionRing p) = 1 := Subtype.ext h
    have q := specialize_mode 1 d
    rw [e,map_one,pow_one] at q
    exact Units.ext q.symm
  · intro h
    have hd : d = 0 := Additive.toMul.injective h
    rw [hd,AddChar.map_zero_eq_one]

theorem mode_trivial (g : Additive (ZMod p)ˣ) (i : ℕ) :
    mode p i g = 1 ↔ g.toMul ^ i = 1 := by
  have e : mode p i g = mode p 1 (i • g) := by
    rw [AddChar.map_nsmul_eq_pow,mode,mode,one_smul,AddChar.nsmul_apply]
  rw [e,mode_one_faithful,toMul_nsmul]

theorem generator_order (g : Additive (ZMod p)ˣ)
    (gen : ∀ a : Additive (ZMod p)ˣ, ∃ j : ℕ, j • g = a) :
    orderOf g.toMul = p-1 := by
  have h : ∀ a, a ∈ Submonoid.powers g.toMul := by
    intro a
    obtain ⟨j,hj⟩ := gen (Additive.ofMul a)
    refine (Submonoid.mem_powers_iff _ _).mpr ⟨j,?_⟩
    rw [← toMul_nsmul,hj]
    rfl
  rw [orderOf_eq_card_of_forall_mem_powers h,Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card]

theorem mode_order (g : Additive (ZMod p)ˣ)
    (gen : ∀ a : Additive (ZMod p)ˣ, ∃ j : ℕ, j • g = a) (i : ℕ) :
    orderOf (mode p i g) = (p-1) / Nat.gcd (p-1) i := by
  have h : orderOf (mode p i g) = orderOf (g.toMul ^ i) := by
    apply orderOf_eq_orderOf_iff.mpr
    intro n
    have e : mode p i g ^ n = mode p (i*n) g := by
      rw [mode,mode,AddChar.nsmul_apply,AddChar.nsmul_apply,pow_mul]
    rw [e,mode_trivial,pow_mul]
  rw [h,orderOf_pow,generator_order g gen]

theorem mode_two_order (hp : Odd p) (g : Additive (ZMod p)ˣ)
    (gen : ∀ a : Additive (ZMod p)ˣ, ∃ j : ℕ, j • g = a) :
    orderOf (mode p 2 g) = (p-1)/2 := by
  have h : 2 ∣ p-1 := by obtain ⟨m,hm⟩ := hp;omega
  rw [mode_order g gen,Nat.gcd_eq_right h]

theorem mode_pos_nontrivial (g : Additive (ZMod p)ˣ)
    (gen : ∀ a : Additive (ZMod p)ˣ, ∃ j : ℕ, j • g = a)
    (i : ℕ) (hi : 0 < i) (lt : i < p-1) : mode p i g ≠ 1 := by
  intro h
  have d := orderOf_dvd_iff_pow_eq_one.mpr ((mode_trivial g i).mp h)
  rw [generator_order g gen] at d
  exact Nat.not_le_of_lt lt (Nat.le_of_dvd hi d)

assert_kernel_only mode_order
assert_kernel_only mode_two_order
assert_kernel_only mode_pos_nontrivial
#print axioms mode_two_order
#print axioms mode_pos_nontrivial
end
end TetraStereo.Four.Law.Spectral.Reduction
