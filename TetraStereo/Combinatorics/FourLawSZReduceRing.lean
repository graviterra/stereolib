import TetraStereo.Combinatorics.FourLawSZReduce

/-! The integral span of the complex direction characters specializes
to the prime field, compatibly with all powers and products. -/
namespace TetraStereo.Four.Law.Spectral.Reduction
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime]
private abbrev G (p : ℕ) := Additive (ZMod p)ˣ

section Eval
variable {A : Type} [CommRing A]

private def ev (f : AddChar (G p) A) (a : G p → ℤ) := ∑ d, f d * (a d : A)

private def single (d : G p) : G p → ℤ := fun e => if d = e then 1 else 0

private theorem ev_single (f : AddChar (G p) A) (d : G p) : ev f (single d) = f d := by
  simp [ev,single,mul_ite]

private theorem ev_add (f : AddChar (G p) A) (a b : G p → ℤ) :
    ev f (a+b) = ev f a + ev f b := by
  simp [ev,mul_add,sum_add_distrib]

private def conv (a b : G p → ℤ) (d : G p) : ℤ := ∑ e, a e * b (d-e)

private theorem ev_mul (f : AddChar (G p) A) (a b : G p → ℤ) :
    ev f (conv a b) = ev f a * ev f b := by
  simp only [ev,conv,Int.cast_sum,Int.cast_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [← mul_sum,sum_mul]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum,← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun d _ => ?_
  simp only [Equiv.coe_addRight,add_sub_cancel_right,AddChar.map_add_eq_mul]
  ring

end Eval

private def residue (p : ℕ) [Fact p.Prime] : AddChar (G p) (ZMod p) where
  toFun d := d.toMul.val
  map_zero_eq_one' := rfl
  map_add_eq_mul' _ _ := rfl

/-- Integral linear combinations of the fundamental character values. -/
def directionRing (p : ℕ) [Fact p.Prime] : Subring ℂ where
  carrier := Set.range (ev (mode p 1))
  zero_mem' := ⟨0, by simp [ev]⟩
  one_mem' := ⟨single 0, by rw [ev_single,AddChar.map_zero_eq_one]⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,ev_add _ a b⟩
  neg_mem' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨-a,by simp [ev,sum_neg_distrib]⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨conv a b,ev_mul _ a b⟩

private def rep (z : directionRing p) : G p → ℤ :=
  (show ∃ a, ev (mode p 1) a = z.val from z.property).choose

private theorem rep_spec (z : directionRing p) : ev (mode p 1) (rep z) = z.val :=
  (show ∃ a, ev (mode p 1) a = z.val from z.property).choose_spec

private theorem residue_spec (z : directionRing p) (a : G p → ℤ)
    (h : ev (mode p 1) a = z.val) :
    ev (residue p) (rep z) = ev (residue p) a := by
  have q := descend_eq 1 (rep z) a ((rep_spec z).trans h.symm)
  simp only [pow_one] at q
  exact q

/-- Specialization is well defined by the vanishing theorem for integral sums. -/
def specialize (p : ℕ) [Fact p.Prime] : directionRing p →+* ZMod p where
  toFun z := ev (residue p) (rep z)
  map_zero' := (residue_spec 0 0 (by simp [ev])).trans (by simp [ev])
  map_one' := (residue_spec 1 (single 0)
    (by rw [ev_single,AddChar.map_zero_eq_one];rfl)).trans
      (by rw [ev_single,AddChar.map_zero_eq_one])
  map_add' z w := (residue_spec (z+w) (rep z + rep w)
    (by rw [ev_add,rep_spec,rep_spec];rfl)).trans (ev_add _ _ _)
  map_mul' z w := (residue_spec (z*w) (conv (rep z) (rep w))
    (by rw [ev_mul,rep_spec,rep_spec];rfl)).trans (ev_mul _ _ _)

private theorem fold_mode (i : ℕ) (d : G p) :
    ev (mode p 1) (single (i • d)) = mode p i d := by
  rw [ev_single,AddChar.map_nsmul_eq_pow,mode,mode,one_smul,AddChar.nsmul_apply]

theorem mode_mem (i : ℕ) (d : Additive (ZMod p)ˣ) : mode p i d ∈ directionRing p :=
  ⟨single (i • d),fold_mode i d⟩

theorem specialize_mode (i : ℕ) (d : Additive (ZMod p)ˣ) :
    specialize p ⟨mode p i d,mode_mem i d⟩ = d.toMul.val ^ i := by
  refine (residue_spec ⟨mode p i d,mode_mem i d⟩ _ (fold_mode i d)).trans ?_
  rw [ev_single,AddChar.map_nsmul_eq_pow]
  rfl

theorem direction_ring_exists (p : ℕ) [Fact p.Prime] :
    ∃ (R : Subring ℂ) (ρ : R →+* ZMod p), ∀ (i : ℕ) (d : Additive (ZMod p)ˣ),
      ∃ h : mode p i d ∈ R, ρ ⟨mode p i d,h⟩ = d.toMul.val ^ i :=
  ⟨directionRing p,specialize p,fun i d => ⟨mode_mem i d,specialize_mode i d⟩⟩

assert_kernel_only mode_mem
assert_kernel_only specialize_mode
assert_kernel_only direction_ring_exists
#print axioms direction_ring_exists

end
end TetraStereo.Four.Law.Spectral.Reduction
