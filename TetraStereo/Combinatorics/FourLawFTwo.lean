import TetraStereo.Combinatorics.FourLawFAbelian

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

def roots (A : Type) [CommGroup A] (p : ℕ) := Nat.card {a : A // a^p = 1}

theorem cyclic {A : Type} [CommGroup A] [Fintype A] [IsCyclic A] (hp : p.Prime) :
    roots A p ≤ p := by
  classical
  rw [roots,Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact IsCyclic.card_pow_eq_one_le hp.pos

theorem additive_cyclic [IsAddCyclic G] : RankLe G 1 := by
  classical
  intro p hp
  rw [tors,Nat.card_eq_fintype_card,Fintype.card_subtype,pow_one]
  exact IsAddCyclic.card_nsmul_eq_zero_le hp.pos

/-- A cyclic subgroup of index at most two costs at most one extra
rank unit, with no classification of binary unit groups. -/
theorem almost {A : Type} [CommGroup A] [Fintype A] (a : A)
    (h : Fintype.card A ≤ 2 * orderOf a) (hp : p.Prime) : roots A p ≤ p^2 := by
  classical
  let m := orderOf (a^p)
  let P := {x : A // x^p = 1}
  let f : P × Fin m → A := fun v => v.1.val * a^v.2.val
  have inj : Function.Injective f := by
    rintro ⟨⟨x,hx⟩,i⟩ ⟨⟨y,hy⟩,j⟩ he
    change x * a^i.val = y * a^j.val at he
    have hh := congrArg (fun b : A => b^p) he
    simp only [mul_pow,hx,hy,one_mul] at hh
    rw [pow_right_comm a i.val,pow_right_comm a j.val] at hh
    obtain rfl : i = j := Fin.ext (pow_injOn_Iio_orderOf (x := a^p) i.isLt j.isLt hh)
    obtain rfl : x = y := mul_right_cancel he
    rfl
  have e := (Fintype.card_le_of_injective f inj).trans h
  rw [Fintype.card_prod,Fintype.card_fin] at e
  have mul : m * (orderOf a).gcd p = orderOf a := by
    unfold m
    rw [orderOf_pow' _ hp.ne_zero,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  rw [roots,Nat.card_eq_fintype_card]
  refine Nat.le_of_mul_le_mul_right (e.trans ?_) (show 0 < m from orderOf_pos _)
  calc
    2 * orderOf a = 2 * (orderOf a).gcd p * m := by rw [mul_assoc,mul_comm _ m,mul]
    _ ≤ p^2 * m := by
      rw [pow_two]
      exact Nat.mul_le_mul_right m (Nat.mul_le_mul hp.two_le (Nat.le_of_dvd hp.pos (Nat.gcd_dvd_right _ _)))

theorem binary (n : ℕ) (hp : p.Prime) : roots (ZMod (2^n))ˣ p ≤ p^2 := by
  by_cases hn : n ≤ 2
  · haveI := (ZMod.isCyclic_units_two_pow_iff n).mpr hn
    exact (cyclic hp).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  let five : (ZMod (2^(m+2)))ˣ := ZMod.unitOfCoprime 5 (Nat.gcd_pow_right_of_gcd_eq_one rfl)
  have o : orderOf five = 2^m := by
    rw [← ZMod.orderOf_five m,show (5 : ZMod (2^(m+2))) = five by rfl,orderOf_units]
  apply almost five _ hp
  rw [o,ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ Nat.prime_two]
  simp [pow_succ',mul_comm]

assert_kernel_only binary

end Spectral

end Law

end
end TetraStereo.Four
