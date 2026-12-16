import TetraStereo.Combinatorics.UniversalRecoverDefectGap

/-! # Recovering periods and the flipped site from an asymmetric word -/
namespace TetraStereo.Combinatorics.Universal.Recover.Defect

open Finset Function

variable {n p k e : ℕ} [NeZero n] {w v : ZMod n → Bool} {t : ZMod n}

/-- An arbitrary error set changes a cyclic mismatch count by at most twice its size. -/
theorem perturb (E : Finset (ZMod n)) (h : ∀ i, i ∉ E → w i = v i) (t : ZMod n) :
    mismatch w t ≤ mismatch v t + 2 * E.card := by
  let B := E.image (fun i => i-t)
  have sub : changes w t ⊆ changes v t ∪ (E ∪ B) := by
    intro i hi
    by_cases a : i ∈ E
    · exact mem_union_right _ (mem_union_left _ a)
    by_cases b : i+t ∈ E
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨i+t,b,add_sub_cancel_right i t⟩))
    have neq := (mem_filter.mp hi).2
    rw [h _ b,h _ a] at neq
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,neq⟩)
  have ub : B.card ≤ E.card := card_image_le
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left ub _)) _))

/-- Thresholding recovers the whole unknown stabilizer after fewer than
half as many substitutions as there are repeated blocks. -/
theorem recover (hd : p ∣ n) (a : Periodic w (p : ZMod n))
    (E : Finset (ZMod n)) (h : ∀ i, i ∉ E → w i = v i) (size : E.card ≤ e)
    (small : 2*e < n/p) (t : ZMod n) :
    mismatch v t ≤ 2*e ↔ Periodic w t := by
  constructor
  · intro u
    by_contra bad
    have lo := gap hd a bad
    have hi := perturb E h t
    omega
  intro u
  have hi := perturb E (fun i hi => (h i hi).symm) t
  rw [zero_iff.mpr u] at hi
  omega

def flip (w : ZMod n → Bool) (b i : ZMod n) := if i = b then !(w i) else w i

theorem two_sites (a : Periodic w t) (nt : t ≠ 0) (b : ZMod n) :
    changes (flip w b) t = {b,b-t} := by
  ext i
  simp only [changes,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,flip,a i]
  by_cases h : i = b
  · subst i
    simp [nt]
  by_cases g : i+t = b
  · have u : i = b-t := eq_sub_iff_add_eq.mpr g
    simp [g,h,u.symm]
  simp [g,h,eq_sub_iff_add_eq]

theorem one_flip (hd : p ∣ n) (a : Periodic w (p : ZMod n)) (rep : 3 ≤ n/p)
    (nt : t ≠ 0) (b : ZMod n) :
    (mismatch (flip w b) t = 2 ↔ Periodic w t) ∧
      (¬ Periodic w t → 2*(n/p)-2 ≤ mismatch (flip w b) t) ∧
      ¬ Periodic (flip w b) t := by
  by_cases h : Periodic w t
  · have y : b ≠ b-t := fun q => nt (by simpa using (sub_eq_self.mp q.symm))
    have z : mismatch (flip w b) t = 2 := by rw [mismatch,two_sites h nt,card_pair y]
    exact ⟨iff_of_true z h,fun u => (u h).elim,fun b => by
      have e := zero_iff.mpr b
      omega⟩
  have lo := gap hd a h
  have hi := perturb (w := w) (v := flip w b) {b}
    (fun i u => (if_neg (show i ≠ b from mt mem_singleton.mpr u)).symm) t
  rw [card_singleton] at hi
  rw [← zero_iff (w := flip w b)]
  exact ⟨⟨fun _ => by omega,fun u => (h u).elim⟩,fun _ => by omega,by omega⟩

theorem recovered_prime (pr : p.Prime) (hd : p ∣ n) (a : Periodic w (p : ZMod n))
    (mix : Mixed w) (rep : 3 ≤ n/p) (hk : ¬ n ∣ k) (b : ZMod n) :
    mismatch (flip w b) (k : ZMod n) = 2 ↔ p ∣ k :=
  (one_flip hd a rep (mt (ZMod.natCast_eq_zero_iff k n).mp hk) b).1.trans
    (prime_period a mix pr)

/-- Two opposite comparisons at an old period of order above two
identify the flipped site itself. -/
theorem locate (a : Periodic w t) (nt : t+t ≠ 0) (b : ZMod n) :
    changes (flip w b) t ∩ changes (flip w b) (-t) = {b} := by
  have nz : t ≠ 0 := fun h => nt (by rw [h,zero_add])
  rw [two_sites a nz,two_sites a.neg (neg_ne_zero.mpr nz),sub_neg_eq_add]
  ext i
  simp only [mem_inter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨l|l,r|r⟩ <;> try assumption
    have eq : b-t = b+t := l.symm.trans r
    have z : -t = t := add_left_cancel (by simpa only [← sub_eq_add_neg] using eq :
      b + -t = b+t)
    exact (nt (by simpa using congrArg (fun x => t+x) z.symm)).elim
  exact fun l => ⟨Or.inl l,Or.inl l⟩

theorem locate_period (hd : p ∣ n) (a : Periodic w (p : ZMod n)) (rep : 3 ≤ n/p)
    (b : ZMod n) : changes (flip w b) (p : ZMod n) ∩ changes (flip w b) (-(p : ZMod n)) = {b} := by
  apply locate a _ b
  have pos := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have small := Nat.mul_lt_mul_of_pos_right (show 2 < n/p by omega) pos
  rw [Nat.div_mul_cancel hd,two_mul] at small
  rw [← Nat.cast_add,ne_eq,ZMod.natCast_eq_zero_iff]
  exact fun h => small.not_ge (Nat.le_of_dvd (by omega) h)

omit [NeZero n] in
theorem restore (w : ZMod n → Bool) (b : ZMod n) : flip (flip w b) b = w := by
  funext i
  by_cases e : i = b <;> simp [flip,e]

assert_kernel_only locate_period
assert_kernel_only restore
assert_kernel_only perturb
assert_kernel_only recover
assert_kernel_only two_sites
assert_kernel_only one_flip
assert_kernel_only recovered_prime
assert_kernel_only locate
end TetraStereo.Combinatorics.Universal.Recover.Defect
