import TetraStereo.KernelOnly
import Mathlib.Algebra.Group.AddChar
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! A coherent choice of complex characters whose integral Fourier sums reduce
to the corresponding powers in the prime field. -/
namespace TetraStereo.Four.Law.Spectral.Reduction
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime]

/-- A polynomial relation at a complex primitive root survives specialization
to any primitive root of the same order in the prime field. -/
theorem polynomial {z : ℂ} {g : ZMod p} (hn : 0 < n)
    (hz : IsPrimitiveRoot z n) (hg : IsPrimitiveRoot g n)
    (P : ℤ[X]) (h : aeval z P = 0) : aeval g P = 0 := by
  have d := minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn) h
  rw [← cyclotomic_eq_minpoly hz hn] at d
  obtain ⟨Q,rfl⟩ := d
  have e : aeval g (cyclotomic n ℤ) = 0 := by
    rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic,← IsRoot.def]
    exact hg.isRoot_cyclotomic hn
  rw [map_mul,e,zero_mul]

theorem integral_sum {z : ℂ} {g : ZMod p} (hn : 0 < n)
    (hz : IsPrimitiveRoot z n) (hg : IsPrimitiveRoot g n)
    {I : Type*} [Fintype I] (a : I → ℤ) (e : I → ℕ)
    (h : (∑ i, (a i : ℂ) * z ^ e i) = 0) :
    (∑ i, (a i : ZMod p) * g ^ e i) = 0 := by
  let P : ℤ[X] := ∑ i, (a i : ℤ[X]) * X ^ e i
  have hc : aeval z P = 0 := by
    simpa only [P,map_sum,map_mul,map_intCast,map_pow,aeval_X] using h
  simpa only [P,map_sum,map_mul,map_intCast,map_pow,aeval_X] using polynomial hn hz hg P hc

private abbrev D (p : ℕ) := Additive (ZMod p)ˣ

private theorem exists_lift (p : ℕ) [Fact p.Prime] :
    ∃ t : AddChar (D p) ℂ,
      (Odd p → t (Additive.ofMul (-1)) = -1) ∧
      ∀ (i : ℕ) (a : D p → ℤ), (∑ d, (i • t) d * (a d : ℂ)) = 0 →
        (∑ d, d.toMul.val ^ i * (a d : ZMod p)) = 0 := by
  have hn : 0 < p-1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  haveI : NeZero (p-1) := ⟨hn.ne'⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card] at hg
  have hG : IsPrimitiveRoot g.val (p-1) :=
    IsPrimitiveRoot.iff_orderOf.mpr (by rw [orderOf_units,hg])
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z (p-1) :=
    ⟨_,Complex.isPrimitiveRoot_exp _ hn.ne'⟩
  have exists_e (d : D p) : ∃ i : ℕ, g.val ^ i = d.toMul.val := by
    obtain ⟨i,_,he⟩ := hG.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one d.toMul.ne_zero)
    exact ⟨i,he⟩
  choose e he using exists_e
  have lift_eq (i j : ℕ) : g.val ^ i = g.val ^ j → z ^ i = z ^ j := by
    intro eq
    have hm := (hG.isOfFinOrder hn.ne').pow_eq_pow_iff_modEq.mp eq
    rw [IsPrimitiveRoot.iff_orderOf.mp hG] at hm
    exact pow_eq_pow_of_modEq hm hz.pow_eq_one
  let t : AddChar (D p) ℂ := {
    toFun := fun d => z ^ e d
    map_zero_eq_one' := by
      apply (lift_eq (e 0) 0 (by rw [he,pow_zero];rfl)).trans (pow_zero _)
    map_add_eq_mul' := by
      intro a b
      rw [← pow_add]
      apply lift_eq
      rw [pow_add,he,he,he]
      rfl }
  refine ⟨t,?_,?_⟩
  · intro hp
    haveI : Fact (2 < p) := ⟨by obtain ⟨m,hm⟩ := hp;omega⟩
    let d : D p := Additive.ofMul (-1)
    change z ^ e d = -1
    have hd : g.val ^ e d = -1 := he d
    have sq : (z ^ e d) ^ 2 = 1 := by
      rw [← pow_mul]
      exact (lift_eq _ 0 (by rw [pow_mul,hd];simp)).trans (pow_zero _)
    refine (sq_eq_one_iff.mp sq).resolve_left fun h => ZMod.neg_one_ne_one (n := p) ?_
    rw [← hd]
    exact (hG.pow_eq_one_iff_dvd _).mpr (hz.dvd_of_pow_eq_one _ h)
  · intro i a h
    have eq : (∑ d, (a d : ℂ) * z ^ (e d * i)) = 0 := by
      simp only [AddChar.nsmul_apply] at h
      simpa only [pow_mul,mul_comm (a _ : ℂ)] using h
    have eq' := integral_sum hn hz hG a (fun d => e d * i) eq
    simpa only [pow_mul,he,mul_comm (a _ : ZMod p)] using eq'

/-- This family is chosen all at once for each prime. -/
def mode (p : ℕ) [Fact p.Prime] (i : ℕ) : AddChar (Additive (ZMod p)ˣ) ℂ :=
  i • (exists_lift p).choose

theorem mode_add (p : ℕ) [Fact p.Prime] (i j : ℕ) :
    mode p (i+j) = mode p i + mode p j := add_smul i j _

theorem mode_odd (hp : Odd p) {i : ℕ} (hi : Odd i) :
    mode p i (Additive.ofMul (-1)) = -1 := by
  rw [mode,AddChar.nsmul_apply,(exists_lift p).choose_spec.1 hp,hi.neg_one_pow]

theorem mode_even (hp : Odd p) {i : ℕ} (hi : Even i) :
    mode p i (Additive.ofMul (-1)) = 1 := by
  rw [mode,AddChar.nsmul_apply,(exists_lift p).choose_spec.1 hp,hi.neg_one_pow]

theorem descend (i : ℕ) (a : Additive (ZMod p)ˣ → ℤ)
    (h : (∑ d, mode p i d * (a d : ℂ)) = 0) :
    (∑ d, d.toMul.val ^ i * (a d : ZMod p)) = 0 :=
  (exists_lift p).choose_spec.2 i a h

theorem descend_eq (i : ℕ) (a b : Additive (ZMod p)ˣ → ℤ)
    (h : (∑ d, mode p i d * (a d : ℂ)) = ∑ d, mode p i d * (b d : ℂ)) :
    (∑ d, d.toMul.val ^ i * (a d : ZMod p)) = ∑ d, d.toMul.val ^ i * (b d : ZMod p) := by
  have eq := descend i (fun d => a d - b d)
    (by simp only [Int.cast_sub,mul_sub,sum_sub_distrib,h,sub_self])
  simpa only [Int.cast_sub,mul_sub,sum_sub_distrib,sub_eq_zero] using eq

assert_kernel_only integral_sum
assert_kernel_only mode_add
assert_kernel_only mode_odd
assert_kernel_only mode_even
assert_kernel_only descend
assert_kernel_only descend_eq
#print axioms descend_eq

end
end TetraStereo.Four.Law.Spectral.Reduction
