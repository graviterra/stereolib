import TetraStereo.Combinatorics.UniversalNoiseHexGeneralBound

/-!
# Sharp ordered opposite-distance bounds

For sorted deficits a ≤ b ≤ c on the flexible branch, c < 2q is
automatic from nonnegative squared distances and q > 1. The range of
the three squared distances is at least q(3−q), with equality only at
the boat. This range bound is independent of a common additive offset.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex.General
variable {q a b c : ℝ} (lo : 1 < q) (hi : q < 3)
include lo hi

private theorem cubic_le {x : ℝ} (hx : x < 2*q)
    (p : 0 ≤ (x-2*q)*(x^2+2*q*x+4*q^2-12*q)) : x ≤ k q := by
  by_contra! lt
  have pos : 0 < x^2 + 2*q*x + 4*q^2 - 12*q := by
    linarith only [k_sq lo hi,mul_pos (sub_pos.mpr lt)
      (show 0 < x+k q+2*q by linarith only [lo,k_pos lo hi,lt])]
  exact p.not_gt (mul_neg_of_neg_of_pos (sub_neg.mpr hx) pos)

variable (ab : 0 ≤ a+b) (asc : a ≤ b) (bsc : b ≤ c) (cap : c < 2*q)
  (line : a*b+b*c+c*a = 0)
  (det : 4*(3-q)*q^2 - 4*q*(a+b+c) - a*b*c = 0)

include ab asc bsc line det in
private theorem order_aux :
    0 ≤ b ∧ k q ≤ c ∧ 0 < b+c ∧ 2*a+b ≤ 0 ∧ 0 ≤ c+2*a := by
  have bp : 0 ≤ b := by linarith only [asc,ab]
  have bot : k q ≤ c := by
    rcases lower lo hi ab (by linarith only [bp,bsc]) (by linarith only [ab,bsc]) line det
      with h|h|h
    · exact (h.trans asc).trans bsc
    · exact h.trans bsc
    exact h
  have pos := (k_pos lo hi).trans_le bot
  have sum : 0 < b+c := by linarith only [bp,pos]
  refine ⟨bp,bot,sum,?_,?_⟩
  · apply nonpos_of_mul_nonpos_right _ sum
    linarith only [line,mul_nonneg bp (sub_nonneg.mpr bsc)]
  apply nonneg_of_mul_nonneg_right _ sum
  linarith only [line,mul_nonneg pos.le (sub_nonneg.mpr bsc)]

include ab asc bsc line det cap in
theorem envelope :
    -k q/2 ≤ a ∧ a ≤ 0 ∧ 0 ≤ b ∧ b ≤ k q ∧ k q ≤ c ∧ c ≤ q*(3-q) := by
  obtain ⟨bp,bot,sum,up,dn⟩ := order_aux lo hi ab asc bsc line det
  have cp := (k_pos lo hi).trans_le bot
  have an : a ≤ 0 := by linarith only [up,bp]
  have pos : 0 < q := by linarith only [lo]
  have midC : 4*(3-q)*q^2 = 4*q*c+(4*q-c^2)*(a+b) := by
    linear_combination det + c*line
  have top : 0 < 4*q-c^2 := by
    by_contra! bad
    have lim : 0 ≤ c-2*(a+b) := by
      apply nonneg_of_mul_nonneg_left _ cp
      linarith only [line,mul_nonneg (sub_nonneg.mpr (asc.trans bsc)) (sub_nonneg.mpr bsc)]
    have ck := cubic_le lo hi cap (by
      linarith only [midC,mul_nonpos_of_nonpos_of_nonneg bad lim])
    have lt := ck.trans_lt (k_lt lo hi)
    linarith only [lo,bad,mul_pos (sub_pos.mpr lt) (show 0 < 2+c by linarith only [cp])]
  refine ⟨?_,an,bp,?_,bot,?_⟩
  · have r : 0 ≤ b+c+4*a := by
      apply nonneg_of_mul_nonneg_right _ sum
      linarith only [line,sq_nonneg (b-c)]
    have small : 0 ≤ 4*q-a^2 := by
      linarith only [top,mul_nonneg (show 0 ≤ c+a by linarith only [an,dn])
        (show 0 ≤ c-a by linarith only [cp,an])]
    have midA : 4*(3-q)*q^2 = 4*q*a+(4*q-a^2)*(b+c) := by
      linear_combination det + a*line
    have l := cubic_le lo hi (show -2*a < 2*q by linarith only [cap,dn])
      (by linarith only [midA,mul_nonneg small r])
    linarith only [l]
  · rcases bp.eq_or_lt with e|posb
    · exact e.ge.trans (k_pos lo hi).le
    have r : 0 ≤ 2*(a+c)-b := by
      apply nonneg_of_mul_nonneg_left _ posb
      linarith only [line,mul_nonneg (sub_nonneg.mpr asc) (sub_nonneg.mpr bsc)]
    have small : 0 ≤ 4*q-b^2 := by
      linarith only [top,mul_nonneg (sub_nonneg.mpr bsc) sum.le]
    have midB : 4*(3-q)*q^2 = 4*q*b+(4*q-b^2)*(a+c) := by
      linear_combination det + b*line
    exact cubic_le lo hi (bsc.trans_lt cap) (by linarith only [midB,mul_nonneg small r])
  apply le_of_mul_le_mul_left _ pos
  linarith only [midC,mul_nonneg top.le ab]

include ab asc bsc line det in
theorem range_lower : q*(3-q) ≤ c-a := by
  obtain ⟨bp,bot,_,up,_⟩ := order_aux lo hi ab asc bsc line det
  have pos : 0 < q := by linarith only [lo]
  have cp := (k_pos lo hi).trans_le bot
  have an : a ≤ 0 := by linarith only [up,bp]
  apply le_of_mul_le_mul_left _ pos
  linarith only [det,mul_nonpos_of_nonneg_of_nonpos pos.le up,
    mul_nonpos_of_nonpos_of_nonneg an (mul_nonneg bp cp.le)]

include ab asc bsc line det in
theorem range_equality (h : c-a = q*(3-q)) : a = 0 ∧ b = 0 ∧ c = q*(3-q) := by
  obtain ⟨bp,bot,_,up,_⟩ := order_aux lo hi ab asc bsc line det
  have pos : 0 < q := by linarith only [lo]
  have cp := (k_pos lo hi).trans_le bot
  have zero : b = 0 := by
    by_contra ne
    have lt := bp.lt_of_ne (Ne.symm ne)
    have an : a < 0 := by linarith only [up,lt]
    linarith only [det,congrArg (fun x => q*x) h,mul_nonpos_of_nonneg_of_nonpos pos.le up,
      mul_neg_of_neg_of_pos an (mul_pos lt cp)]
  exact ⟨by linarith only [ab,asc,zero],zero,by linarith only [h,ab,asc,zero]⟩

private def Limits (q a b c : ℝ) : Prop :=
  (q*(3-q) ≤ |a-b| ∨ q*(3-q) ≤ |b-c| ∨ q*(3-q) ≤ |c-a|) ∧
  (a < 2*q → b < 2*q → c < 2*q →
    (-k q/2 ≤ a ∧ a ≤ q*(3-q)) ∧ (-k q/2 ≤ b ∧ b ≤ q*(3-q)) ∧
    (-k q/2 ≤ c ∧ c ≤ q*(3-q)))

omit lo hi in
private theorem Limits.rotate (m : Limits q b c a) : Limits q a b c := by
  constructor
  · exact m.1.elim (fun h => .inr (.inl h)) (fun h => h.elim
      (fun t => .inr (.inr t)) (fun t => .inl t))
  intro x y z
  obtain ⟨hb,hc,ha⟩ := m.2 y z x
  exact ⟨ha,hb,hc⟩

omit lo hi in
private theorem Limits.swap (m : Limits q b a c) : Limits q a b c := by
  constructor
  · rw [abs_sub_comm a b,abs_sub_comm b c,abs_sub_comm c a]
    exact m.1.imp_right Or.symm
  intro x y z
  obtain ⟨hb,ha,hc⟩ := m.2 y x z
  exact ⟨ha,hb,hc⟩

include ab asc bsc line det in
private theorem sorted_limits : Limits q a b c := by
  refine ⟨.inr (.inr ((range_lower lo hi ab asc bsc line det).trans (le_abs_self _))),?_⟩
  intro _ _ hc
  obtain ⟨l,_,_,_,_,u⟩ := envelope lo hi ab asc bsc hc line det
  exact ⟨⟨l,(asc.trans bsc).trans u⟩,⟨l.trans asc,bsc.trans u⟩,
    ⟨l.trans (asc.trans bsc),u⟩⟩

include ab line det in
private theorem limits (bc : 0 ≤ b+c) (ca : 0 ≤ c+a) : Limits q a b c := by
  rcases le_total a b with h|h
  · rcases le_total b c with g|g
    · exact sorted_limits lo hi ab h g line det
    rcases le_total a c with j|j
    · exact (Limits.rotate (Limits.rotate (Limits.swap (sorted_limits lo hi
        (show 0 ≤ a+c by linarith only [ca]) j g (by linarith only [line])
          (by linarith only [det])))))
    exact (Limits.rotate (Limits.rotate (sorted_limits lo hi ca j h
      (by linarith only [line]) (by linarith only [det]))))
  rcases le_total a c with g|g
  · exact Limits.swap (sorted_limits lo hi (show 0 ≤ b+a by linarith only [ab]) h g
      (by linarith only [line]) (by linarith only [det]))
  rcases le_total b c with j|j
  · exact Limits.rotate (sorted_limits lo hi bc j g
      (by linarith only [line]) (by linarith only [det]))
  exact Limits.rotate (Limits.swap (sorted_limits lo hi (show 0 ≤ c+b by linarith only [bc])
    j h (by linarith only [line]) (by linarith only [det])))

theorem range_gap (p : 0 ≤ a+b) (r : 0 ≤ b+c) (s : 0 ≤ c+a)
    (l : a*b+b*c+c*a = 0)
    (d : 4*(3-q)*q^2 - 4*q*(a+b+c) - a*b*c = 0) :
    q*(3-q) ≤ |a-b| ∨ q*(3-q) ≤ |b-c| ∨ q*(3-q) ≤ |c-a| :=
  (limits lo hi p l d r s).1

theorem bounds (p : 0 ≤ a+b) (r : 0 ≤ b+c) (s : 0 ≤ c+a)
    (l : a*b+b*c+c*a = 0)
    (d : 4*(3-q)*q^2 - 4*q*(a+b+c) - a*b*c = 0)
    (ha : a < 2*q) (hb : b < 2*q) (hc : c < 2*q) :
    (-k q/2 ≤ a ∧ a ≤ q*(3-q)) ∧ (-k q/2 ≤ b ∧ b ≤ q*(3-q)) ∧
    (-k q/2 ≤ c ∧ c ≤ q*(3-q)) :=
  (limits lo hi p l d r s).2 ha hb hc

assert_kernel_only range_gap
assert_kernel_only bounds
assert_kernel_only envelope
assert_kernel_only range_lower
assert_kernel_only range_equality
end TetraStereo.Combinatorics.Universal.Noise.Hex.General
