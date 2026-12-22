import TetraStereo.Combinatorics.FourLawSeriesRows

namespace TetraStereo.Four.Series
noncomputable section
open Finset PowerSeries
open scoped Polynomial
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K : Type} [Field K]

/-- No term containing two corrections can contribute through this degree. -/
def Late (f : PowerSeries K) (m : ℕ) :=
  ∀ i j, 2 ≤ i → 2 ≤ j → coeff i f ≠ 0 → coeff j f ≠ 0 → m < i+j

theorem Late.vanish {f : PowerSeries K} {m n : ℕ} (h : Late f m) (le : n ≤ m) (q : ℕ) :
    middle f n q 2 = 0 := by
  apply middle_zero
  intro i j e a b hi hj
  exact (h i j a b hi hj).not_ge (e.trans_le le)

variable {p : ℕ} [Fact p.Prime] {f : PowerSeries (ZMod p)}

theorem Shape.linear (s : Shape p f) {m n : ℕ} (late : Late f m) (le : n ≤ m)
    (lo : 9 ≤ n) (lt : n < p) (ban : OddBan n) :
    coeff n f = coeff 1 f * coeff (n-1) f ∧ coeff (n-2) f = 0 := by
  have rows := s.rows (j:=3) (v:=0) (by omega) lt ban (late.vanish le)
    (fun q => by rw [late.vanish (show n-1 ≤ m by omega),zero_mul])
  rw [mul_zero] at rows
  obtain ⟨dx,dy⟩ := rows.linear lo lt
  exact ⟨sub_eq_zero.mp dx, (mul_eq_zero.mp dy).resolve_left (pow_ne_zero _ s.lead)⟩

theorem Shape.even (s : Shape p f) {m n : ℕ} (late : Late f m) (le : n ≤ m)
    (lo : 3 ≤ n) (lt : n < p) (ev : n%2=0) (ban : Ban n) :
    coeff n f = coeff 1 f * coeff (n-1) f := by
  have e := s.pair n lt ban
  rw [edge_even s.unit (by omega) ev,middle_eq _ _ _ _ (by omega),late.vanish le,
    odd_sign (show (n-1)%2=1 by omega),pow_one,Nat.choose_zero_right,
    Nat.choose_zero_right,Nat.cast_one] at e
  have two : (2 : ZMod p) ≠ 0 := by simpa using nz 2 (by omega) (by omega : 2 < p)
  apply mul_left_cancel₀ two
  linear_combination e

theorem Shape.force (s : Shape p f) {j : ℕ} (lo : 2 ≤ j) (hi : j+3 < p)
    (hit : coeff j f ≠ 0) (late : Late f (j+3))
    (prev : ∀ i, 2 ≤ i → i < j → coeff i f ≠ 0 → i%12 = 2) :
    j%12 = 2 ∧ coeff (j+1) f = 0 := by
  have a : 6 ≤ j := by by_contra! low; exact hit (s.flat _ lo (by omega))
  have b : j%12 ≠ 0 := fun z => hit (s.clear _ (by omega) z)
  have left (u : (j-1)%12 ≠ 2) : coeff (j-1) f = 0 := by
    by_contra t
    exact u (prev _ (by omega) (by omega) t)
  have succ_zero (ban : OddBan (j+3)) : coeff (j+1) f = 0 := by
    have z := (s.linear late le_rfl (by omega) hi ban).2
    rwa [show j+3-2 = j+1 by omega] at z
  have ev : j%2 = 0 := by
    by_contra bad
    apply hit
    by_cases c : j%3 = 0
    · have z := (s.linear late (show j+2 ≤ j+3 by omega) (by omega) (by omega)
        (by unfold OddBan; omega)).2
      rwa [Nat.add_sub_cancel] at z
    have bn : OddBan j := ⟨by omega,c⟩
    by_cases l : 9 ≤ j
    · rw [(s.linear late (by omega) l (by omega) bn).1,left (by omega),mul_zero]
    have h7 : j=7 := by omega
    have rows := s.rows (j:=3) (v:=0) (by omega) (by omega : j<p) bn
      (late.vanish (by omega))
      (fun q => by rw [late.vanish (show j-1 ≤ j+3 by omega),zero_mul])
    have e := rows.one
    unfold delta lower at e
    rw [left (by omega), s.flat (j-2) (by omega) (by omega),mul_zero,mul_zero,
      sub_zero,mul_zero,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (nz _ (by omega) (by omega : j < p))
  by_cases r : j%12 = 2
  · exact ⟨r,succ_zero (by unfold OddBan; omega)⟩
  exfalso
  by_cases t : j%12 = 10
  · have z := succ_zero (by unfold OddBan; omega)
    have eq := (s.linear late (show j+1 ≤ j+3 by omega) (by omega) (by omega)
      (by unfold OddBan; omega)).1
    rw [Nat.add_sub_cancel,z] at eq
    exact mul_ne_zero s.lead hit eq.symm
  apply hit
  rw [s.even late (by omega) (by omega) (by omega) ev ⟨b,r,t⟩,left (by omega),mul_zero]


/-- The least correction after the linear term must be above half the range.
The coefficient at 2j+1 would otherwise be the sum of the two linear terms
and the square contribution, with nonsingular comparison matrix. -/
theorem Shape.late (s : Shape p f) (twelve : 12 ∣ p-1) : Late f (p-1) := by
  classical
  intro a b ha hb na nb
  by_contra! small
  have ex : ∃ i, 2 ≤ i ∧ coeff i f ≠ 0 := ⟨a,ha,na⟩
  let j := Nat.find ex
  have low (i : ℕ) (hi : 2 ≤ i) (ni : coeff i f ≠ 0) : j ≤ i :=
    Nat.find_min' ex ⟨hi,ni⟩
  obtain ⟨hj,nj⟩ : 2 ≤ j ∧ coeff j f ≠ 0 := Nat.find_spec ex
  have lo : 6 ≤ j := by by_contra! k; exact nj (s.flat _ hj (by omega))
  have ja := low a ha na
  have jb := low b hb nb
  have late : Late f (j+3) := by
    intro i l hi hl ni nl
    have := low i hi ni
    have := low l hl nl
    omega
  obtain ⟨res,zero⟩ := s.force hj (by omega) nj late
    (fun i hi lt ni => (lt.not_ge (low i hi ni)).elim)
  have lo' : 14 ≤ j := by omega
  have lt : 2*j+1 < p := by omega
  have top (q : ℕ) : middle f (2*j+1) q 2 = 0 := by
    apply middle_zero
    intro i l sum hi hl ni nl
    have := low i hi ni
    have := low l hl nl
    have ii : i ≠ j+1 := fun eq => ni (eq.symm ▸ zero)
    have ll : l ≠ j+1 := fun eq => nl (eq.symm ▸ zero)
    omega
  have prev (q : ℕ) : middle f (2*j+1-1) q 2 = coeff j f ^ 2 * j.choose q := by
    rw [middle_single (r:=j) q (by omega) hj,even_sign (show j%2=0 by omega),mul_one]
    intro i l sum hi hl ni nl
    have := low i hi ni
    have := low l hl nl
    omega
  have rows := s.rows (by omega) lt (by unfold OddBan; omega) top prev
  exact mul_ne_zero s.lead (pow_ne_zero _ nj) (rows.quadratic lo' lt)

theorem Shape.support (s : Shape p f) (twelve : 12 ∣ p-1) (n : ℕ)
    (lo : 2 ≤ n) (hi : n ≤ p-4) (hit : coeff n f ≠ 0) : n%12 = 2 := by
  have late := s.late twelve
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have a : Late f (n+3) := by
      intro i j hi hj ni nj
      have := late i j hi hj ni nj
      omega
    exact (s.force lo (by omega) hit a (fun i li lt => ih i lt li (by omega))).1

end
end TetraStereo.Four.Series
