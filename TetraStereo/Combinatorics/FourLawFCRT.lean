import TetraStereo.Combinatorics.FourLawFTwo

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

theorem split {A B C : Type} [CommGroup A] [CommGroup B] [CommGroup C]
    [Fintype A] [Fintype B] [Fintype C] (f : A ≃* B × C) :
    roots A p ≤ roots B p * roots C p := by
  classical
  let g : {a : A // a^p = 1} → {b : B // b^p = 1} × {c : C // c^p = 1} :=
    fun a => (⟨(f a.val).1,congrArg Prod.fst (show (f a.val)^p = 1 by
      rw [← map_pow,a.property,map_one])⟩,⟨(f a.val).2,congrArg Prod.snd
      (show (f a.val)^p = 1 by rw [← map_pow,a.property,map_one])⟩)
  have e : Function.Injective g := fun a b h => Subtype.ext (f.injective
    (Prod.ext (congrArg (fun z => z.1.val) h) (congrArg (fun z => z.2.val) h)))
  simp only [roots,Nat.card_eq_fintype_card]
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_injective g e

def cost (n : ℕ) := n.primeFactors.card + if 2 ∣ n then 1 else 0

theorem cost_mul {a b : ℕ} (h : a.Coprime b) : cost (a*b) = cost a + cost b := by
  unfold cost
  rw [h.primeFactors_mul,card_union_of_disjoint h.disjoint_primeFactors]
  simp only [Nat.prime_two.dvd_mul]
  have hne : ¬(2 ∣ a ∧ 2 ∣ b) := by
    rintro ⟨ha,hb⟩
    have hh := Nat.dvd_gcd ha hb
    rw [h.gcd_eq_one] at hh
    omega
  split_ifs <;> omega

theorem unit_torsion (n : ℕ) (hn : n ≠ 0) (hp : p.Prime) :
    roots (ZMod n)ˣ p ≤ p ^ cost n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => simp [cost,roots,hp.ne_zero]
  | prime_pow q k hq hk =>
    unfold cost
    rw [Nat.primeFactors_pow q hk.ne',hq.primeFactors,card_singleton]
    by_cases h : q = 2
    · subst q
      rw [if_pos (dvd_pow_self 2 hk.ne')]
      exact binary k hp
    haveI : NeZero (q^k) := ⟨hn⟩
    haveI := ZMod.isCyclic_units_of_prime_pow q hq h k
    refine (cyclic hp).trans ?_
    exact Nat.le_self_pow (by omega) _
  | coprime a b ha hb h ia ib =>
    haveI : NeZero a := ⟨by omega⟩
    haveI : NeZero b := ⟨by omega⟩
    rw [cost_mul h,pow_add]
    exact (split ((Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans
      MulEquiv.prodUnits)).trans (Nat.mul_le_mul (ia (by omega)) (ib (by omega)))

abbrev Frame (n : ℕ) := Additive (ZMod n)ˣ × ZMod 2

theorem frame_rank (n : ℕ) [NeZero n] : RankLe (Frame n) (n.primeFactors.card+2) := by
  classical
  intro p hp
  let f : {a : Frame n // p • a = 0} → {u : (ZMod n)ˣ // u^p = 1} × ZMod 2 :=
    fun a => (⟨a.val.1.toMul, congrArg (fun z : Frame n => z.1.toMul) a.property⟩,a.val.2)
  have inj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Additive.ofMul (Subtype.ext_iff.mp (congrArg Prod.fst e))
    · have eq := congrArg Prod.snd e
      exact eq
  have e := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,ZMod.card] at e
  rw [tors,Nat.card_eq_fintype_card]
  refine e.trans ?_
  have t := unit_torsion n (NeZero.ne n) hp
  rw [roots,Nat.card_eq_fintype_card] at t
  rw [pow_succ]
  exact Nat.mul_le_mul (t.trans (Nat.pow_le_pow_right hp.pos (by unfold cost;split <;> omega))) hp.two_le

assert_kernel_only frame_rank

end Spectral

end Law

end
end TetraStereo.Four
