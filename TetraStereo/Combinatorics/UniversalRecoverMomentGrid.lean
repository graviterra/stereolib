import TetraStereo.Combinatorics.UniversalRecoverMoments

/-!
# Residue counts on a repeated word

In its own period, each residue class is uniformly colored. In a
coprime period, each class has the same number of up sites.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic
open Finset

variable {n p q r : ℕ} [NeZero n] {x y : ℕ → Bool}

private def hits (n : ℕ) (x : ℕ → Bool) (i : Fin p) :=
  ((range n).filter fun j => x j = true ∧ j%p = i.val).card

private theorem register_hits (x : ℕ → Bool) (i : Fin p) :
    counts (Defect.register n x) p i = hits n x i := by
  refine card_bij (fun j _ => j.val) ?_ ?_ ?_
  · exact fun j hj => mem_filter.mpr ⟨mem_range.mpr j.val_lt,(mem_filter.mp hj).2⟩
  · exact fun _ _ _ _ eq => ZMod.val_injective n eq
  intro j hj
  obtain ⟨r,b⟩ := mem_filter.mp hj
  have e : (j : ZMod n).val = j := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp r)]
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,by simpa [Defect.register,e]⟩,e⟩

private theorem repeat_hits (pr : p ∣ r) (qr : q ∣ r) (hy : Word q y) (i : Fin p) (t : ℕ) :
    hits (t*r) y i = t * hits r y i := by
  have shift (j : ℕ) : (j+r)%p = j%p := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd pr,Nat.add_zero,Nat.mod_mod]
  simp only [hits,← Nat.count_eq_card_filter_range]
  induction t with
  | zero => simp
  | succ t ih => simp only [Nat.succ_mul,Nat.count_add',hy.shift qr,shift,ih]

theorem counts_same (pn : p ∣ n) (hx : Word p x) (i : Fin p) :
    counts (Defect.register n x) p i = if x i.val then n/p else 0 := by
  have eq : (range p).filter (fun j => x j = true ∧ j%p = i.val) =
      if x i.val then {i.val} else ∅ := by
    ext j
    by_cases lt : j < p
    · by_cases e : j = i.val
      · subst j
        cases h : x i.val <;> simp [lt,Nat.mod_eq_of_lt lt,h]
      cases x i.val <;> simp [lt,Nat.mod_eq_of_lt lt,e]
    have ne : j ≠ i.val := fun h => lt (h ▸ i.isLt)
    cases x i.val <;> simp [lt,ne]
  have e := repeat_hits dvd_rfl dvd_rfl hx i (n/p)
  rw [Nat.div_mul_cancel pn] at e
  rw [register_hits,e,hits,eq]
  cases x i.val <;> simp

theorem counts_coprime (cop : p.Coprime q) (pn : p ∣ n) (qn : q ∣ n)
    (hy : Word q y) (i : Fin p) :
    counts (Defect.register n y) p i = n/(p*q)*weight q y := by
  have hp := Nat.pos_of_dvd_of_pos pn (NeZero.pos n)
  have hq := Nat.pos_of_dvd_of_pos qn (NeZero.pos n)
  have block : hits (p*q) y i = weight q y := by
    refine card_bij (fun j _ => j%q) ?_ ?_ ?_
    · intro j hj
      have h := (mem_filter.mp hj).2.1
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),(hy.1 j).symm.trans h⟩
    · intro j hj k hk h
      have e : j%(p*q) = k%(p*q) := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
        ⟨(mem_filter.mp hj).2.2.trans (mem_filter.mp hk).2.2.symm,h⟩
      rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1),
        Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hk).1)] at e
    intro j hj
    obtain ⟨lt,up⟩ := mem_filter.mp hj
    let c := Nat.chineseRemainder cop i.val j
    have l : c.val % p = i.val := Eq.trans c.property.1 (Nat.mod_eq_of_lt i.isLt)
    have r : c.val % q = j := Eq.trans c.property.2 (Nat.mod_eq_of_lt (mem_range.mp lt))
    refine ⟨c.val,mem_filter.mpr ⟨mem_range.mpr
      (Nat.chineseRemainder_lt_mul cop i.val j hp.ne' hq.ne'),?_,l⟩,r⟩
    rwa [hy.1 c.val,r]
  have e := repeat_hits (dvd_mul_right p q) (dvd_mul_left q p) hy i (n/(p*q))
  rw [Nat.div_mul_cancel (cop.mul_dvd_of_dvd_of_dvd pn qn),block] at e
  rwa [register_hits]

theorem counts_cross (hp : p.Prime) (hq : q.Prime) (pn : p ∣ n) (qn : q ∣ n)
    (ne : p ≠ q) (hy : Word q y) (i : Fin p) :
    counts (Defect.register n y) p i = n/(p*q)*weight q y :=
  counts_coprime ((Nat.coprime_primes hp hq).mpr ne) pn qn hy i

assert_kernel_only counts_same
assert_kernel_only counts_coprime
assert_kernel_only counts_cross
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
