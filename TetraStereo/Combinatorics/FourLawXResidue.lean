import TetraStereo.Combinatorics.FourLawXSplit

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

open Polynomial

theorem reduce_zero {z : ℂ} {a : ZMod p} (hn : 0 < n)
    (hz : IsPrimitiveRoot z n) (ha : IsPrimitiveRoot a n)
    (P : ℤ[X]) (h : aeval z P = 0) : aeval a P = 0 := by
  have d := minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn) h
  rw [← cyclotomic_eq_minpoly hz hn] at d
  obtain ⟨Q,rfl⟩ := d
  have e : aeval a (cyclotomic n ℤ) = 0 := by
    rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic,← IsRoot.def]
    exact ha.isRoot_cyclotomic hn
  rw [map_mul,e,zero_mul]

theorem generator (p : ℕ) [Fact p.Prime] :
    ∃ a : ZMod p, IsPrimitiveRoot a (p-1) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card] at hg
  exact ⟨g.val,IsPrimitiveRoot.iff_orderOf.mpr (by rw [orderOf_units,hg])⟩

def marked (x : Word p) (j : ℕ) : ZMod p := ∑ a ∈ ones x, a^j

def code (a : ZMod p) (x : Word p) : ℤ[X] :=
  ∑ i ∈ range (p-1), if x (a^i) then X^i else 0

theorem eval_code {a : ZMod p} (ha : IsPrimitiveRoot a (p-1))
    (x : Word p) {j : ℕ} (hj : 0 < j) :
    aeval (a^j) (code a x) = marked x j := by
  have hn : 0 < p-1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  haveI : NeZero (p-1) := ⟨hn.ne'⟩
  have e : (∑ i ∈ range (p-1), if x (a^i) then (a^i)^j else 0) =
      ∑ y ∈ univ.erase (0:ZMod p), if x y then y^j else 0 := by
    apply sum_bij (fun i _ => a^i)
    · exact fun i _ => mem_erase.mpr ⟨pow_ne_zero _ (ha.ne_zero hn.ne'),mem_univ _⟩
    · exact fun i hi l hl => ha.pow_inj (mem_range.mp hi) (mem_range.mp hl)
    · intro y hy
      obtain ⟨i,hi,eq⟩ :=
        ha.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (mem_erase.mp hy).1)
      exact ⟨i,mem_range.mpr hi,eq⟩
    · intros; rfl
  rw [code,map_sum,marked,ones,sum_filter,← add_sum_erase _ _ (mem_univ (0:ZMod p)),
    zero_pow hj.ne',ite_self,zero_add,← e]
  refine sum_congr rfl fun i _ => ?_
  simp only [apply_ite (aeval (a^j)),map_pow,aeval_X,map_zero,pow_right_comm a j i]

assert_kernel_only reduce_zero
assert_kernel_only eval_code

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
