import TetraStereo.Gaussian.HatArithmeticFree
import Mathlib.Data.Int.GCD

/-!
# Graviterra — an exact dyadic coordinate direction for each vector

A vector x of a free dyadic stage has a factorization x = 2^k y and
an additive functional taking x to 2^k. Only the smallest valuation of
a coordinate is needed. There is no basis completion.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

variable {A : Type} [AddCommGroup A] {N : ℕ}

theorem cyclic_direction (x : RingAt N) :
    ∃ k ≤ N, ∃ (y : RingAt N) (z : ℤ),
      x = (2^k : ℕ) • y ∧ z • x = ↑((2:ℕ)^k) := by
  obtain ⟨k,hk,hg⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right x.val (2^N))
  obtain ⟨w,hw⟩ := (show (2:ℕ)^k ∣ x.val from hg ▸ Nat.gcd_dvd_left x.val (2^N))
  refine ⟨k,hk,(w : RingAt N),Nat.gcdA x.val (2^N),?_,?_⟩
  · rw [nsmul_eq_mul,← Nat.cast_mul,← hw,ZMod.natCast_zmod_val]
  have he := congrArg (fun a : ℤ => (a : RingAt N)) (Nat.gcd_eq_gcd_ab x.val (2^N))
  dsimp only at he
  rw [hg,Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,
    Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_self,zero_mul,add_zero] at he
  rw [zsmul_eq_mul,mul_comm]
  exact he.symm

theorem Free.direction (f : Free N A) (x : A) :
    ∃ k ≤ N, ∃ (y : A) (p : A →+ RingAt N),
      x = (2^k : ℕ) • y ∧ p x = ↑((2:ℕ)^k) := by
  classical
  obtain ⟨I,fi,⟨e⟩⟩ := f
  cases isEmpty_or_nonempty I with
  | inl hi =>
    refine ⟨N,le_rfl,0,0,e.injective (funext fun i => isEmptyElim i),?_⟩
    exact (ZMod.natCast_self _).symm
  | inr hi =>
    choose k hk y z hx hz using fun i => cyclic_direction (e x i)
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ k Finset.univ_nonempty
    let v := fun j => (2^(k j-k i) : ℕ) • y j
    let p := (Pi.evalAddMonoidHom (fun _ : I => RingAt N) i).comp e.toAddMonoidHom
    refine ⟨k i,hk i,e.symm v,z i • p,?_,hz i⟩
    apply e.injective
    rw [map_nsmul,e.apply_symm_apply]
    funext j
    change e x j = (2^(k i) : ℕ) • (2^(k j-k i) : ℕ) • y j
    rw [← mul_smul,← pow_add,Nat.add_sub_of_le (hi j (Finset.mem_univ _)),hx]

#print axioms cyclic_direction
#print axioms Free.direction

end Graviterra.Hat.Arithmetic
