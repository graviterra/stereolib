import TetraStereo.Combinatorics.UniversalRingBoundaryScan

/-! # Rotational periods from the tips of the harmonic regions -/
namespace TetraStereo.Combinatorics.RingBoundary.Scan
open ZMod AddChar Harmonic Universal.Choice.Orbit Equiv
noncomputable section

variable {n : ℕ} [NeZero n]

theorem translated (f : ZMod n → ℂ) (k l : ZMod n) :
    dft (fun j => f (k+j)) l = stdAddChar (k*l) * dft f l := by
  rw [dft_apply,dft_apply,Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addLeft k)
  intro j
  simp only [Equiv.coe_addLeft,smul_eq_mul,← mul_assoc,← map_add_eq_mul,
    show k*l + -((k+j)*l) = -(j*l) by ring]

theorem tip (d : ℕ) (hd : 0 < d) (z : ℂ) :
    (measure d z ∈ frontier (Set.range (measure d)) ∧ (measure d z).1 = 0) ↔ z = 0 := by
  rw [frontier_iff hd]
  simp only [Harmonic.measure, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · exact fun h => h.2
  rintro rfl
  simp [zero_pow hd.ne']

def Tips (k : ZMod n) (f : ZMod n → ℂ) :=
  ∀ l, stdAddChar (k*l) ≠ 1 →
    let d := orderOf (freq l)
    measure d (dft f l) ∈ frontier (Set.range (measure d)) ∧
      (measure d (dft f l)).1 = 0

theorem tips_iff (k : ZMod n) (f : ZMod n → ℂ) :
    Tips k f ↔ ∀ j, f (k+j) = f j := by
  have eq : (∀ j, f (k+j) = f j) ↔ dft (fun j => f (k+j)) = dft f :=
    (funext_iff.symm.trans dft.injective.eq_iff.symm)
  rw [eq,funext_iff,Tips]
  apply forall_congr'
  intro l
  have fin : IsOfFinOrder (freq l) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, NeZero.pos _, freq_pow l⟩
  dsimp only
  rw [tip _ fin.orderOf_pos, translated]
  constructor
  · intro h
    by_cases hc : stdAddChar (k*l) = 1
    · rw [hc,one_mul]
    rw [h hc,mul_zero]
  · intro h ne
    by_contra nz
    exact ne (mul_right_cancel₀ nz (h.trans (one_mul _).symm))

variable {I : Type} (s : Sweep n I) (m : Marking I) (D : Table I)

def periodic (k : ZMod n) :=
  ∀ r, Tips k (fun j => (sample m D s.step r j : ℂ))

theorem periodic_iff (k : ZMod n) : periodic s m D k ↔
    Allowed m (s.step k) ∧ Preserved D (s.step k) := by
  rw [← panel_iff]
  simp only [periodic,tips_iff,Complex.ofReal_inj]
  constructor
  · intro h c i j
    simpa [sample,s.zero] using h (c,i,j) 0
  · rintro h ⟨c,i,j⟩ l
    simp only [sample,s.add,h]

assert_kernel_only translated
assert_kernel_only tip
assert_kernel_only tips_iff
assert_kernel_only periodic_iff

end
end TetraStereo.Combinatorics.RingBoundary.Scan
