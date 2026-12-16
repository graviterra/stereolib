import TetraStereo.Combinatorics.FourBase

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

/-! Separation of quadratic bounds for non-pulse source masks. -/
private theorem excess {P Q k l b d : ℝ}
    (hp : 4 ≤ P) (pq : P+1 ≤ Q) (hk : 2 ≤ k) (kp : 2*k ≤ P)
    (hl : 1 ≤ l) (lq : l+1 ≤ Q) (size : k+3 ≤ P ∨ (P=4 ∧ 2*l ≤ Q))
    (hd : 2*d = (k-1)*(Q-2)+(l-1)*(P-2*k)) (hb : 0 ≤ b)
    (be : 2*b ≤ P+Q-2) :
    k*b^2 ≤ (b+d)^2 ∧ (P-k)*l ≤ 4*d := by
  have n : 0 ≤ (l-1)*(P-2*k) := mul_nonneg (by linarith) (by linarith)
  have t : (3*k+4)*b ≤ 7*(b+d) := by
    nlinarith only [hd,n,mul_nonneg (show 0 ≤ k-1 by linarith)
      (show 0 ≤ 7*(Q-2)-6*b by linarith)]
  constructor
  · have t' := pow_le_pow_left₀ (show 0 ≤ (3*k+4)*b by
      exact mul_nonneg (by linarith) hb) t 2
    have z := mul_nonneg (mul_nonneg (show 0 ≤ k-1 by linarith)
      (show 0 ≤ 9*k-16 by linarith)) (sq_nonneg b)
    linarith only [t',z]
  rcases size with s|⟨s,a⟩
  · rcases le_total (3*k) P with lo|hi
    · have u : 0 ≤ l*(P-3*k) := mul_nonneg (by linarith) (by linarith)
      have v := mul_nonneg (show 0 ≤ k-2 by linarith) (show 0 ≤ Q-2 by linarith)
      linarith only [u,v,hd,hk,pq]
    · have u := mul_nonneg (show 0 ≤ Q-1-l by linarith) (show 0 ≤ 3*k-P by linarith)
      have v := mul_nonneg (show 0 ≤ P-k-3 by linarith) (show 0 ≤ Q-3 by linarith)
      linarith only [u,v,hd,pq,hp]
  · have eq : k = 2 := by linarith
    rw [eq,s] at hd ⊢
    linarith

theorem quadratic {P Q k l W E a b : ℝ}
    (hp : 4 ≤ P) (pq : P+1 ≤ Q) (hk : 1 ≤ k) (kp : 2*k ≤ P)
    (hl : 1 ≤ l) (lq : l+1 ≤ Q) (size : k+3 ≤ P ∨ (P=4 ∧ 2*l ≤ Q))
    (regular : (k = 1 ∧ 2 ≤ l) ∨ 2 ≤ k)
    (he : 2*E = P+Q-2) (ha : 2*a = W+k*Q-E) (hb : 2*b = W-l*P+E)
    (low : 0 ≤ b) (high : b ≤ E) :
    l*W+(l+b)*b ≤ a^2/k+(W-a)^2/(P-k) := by
  let d := (k*Q+l*P-2*k*l-2*E)/2
  let D := E-b
  have hp' : 0 < P-k := by linarith
  have hk' : 0 < k := by linarith
  have hd : 2*d = (k-1)*(Q-2)+(l-1)*(P-2*k) := by dsimp [d]; linarith
  have ha' : a = b+d+k*l := by dsimp [d]; linarith
  have hw : W-a = (P-k)*l-(D+d) := by dsimp [D]; linarith
  have eq : a^2/k+(W-a)^2/(P-k)-(l*W+(l+b)*b) =
      ((b+d)^2/k-b^2) + ((D+d)^2/(P-k)-l*D) := by
    calc
      _ = ((b+d)^2/k-b^2) + ((D+d)^2/(P-k)-l*D) +
          l*(2*b-W+l*P-E) := by
        rw [hw,ha']
        have w : W = 2*b+l*P-E := by linarith
        rw [w]
        dsimp [D]
        field_simp
        ring
      _ = _ := by rw [show 2*b-W+l*P-E = 0 by linarith]; ring
  apply sub_nonneg.mp
  rw [eq]
  rcases regular with ⟨r,s⟩|s
  · subst k
    rw [div_one]
    have d1 : 0 ≤ d := by
      nlinarith [mul_nonneg (show 0 ≤ l-1 by linarith) (show 0 ≤ P-2 by linarith)]
    have d2 : P*l ≤ 4*(d+l/2) := by
      nlinarith only [hd,mul_nonneg (show 0 ≤ l-2 by linarith) (show 0 ≤ P-2 by linarith)]
    have d3 : (P-1)*l^2 ≤ 4*(d^2+l*d) := by
      have t := pow_le_pow_left₀ (show 0 ≤ P*l by exact mul_nonneg (by linarith) (by linarith)) d2 2
      linarith only [t,mul_nonneg (mul_nonneg (show 0 ≤ P by linarith)
        (show 0 ≤ P-4 by linarith)) (sq_nonneg l)]
    have z : l*D-d^2 ≤ (D+d)^2/(P-1) := by
      rw [le_div_iff₀ hp']
      linarith only [sq_nonneg (2*(D+d)-(P-1)*l),
        mul_le_mul_of_nonneg_right d3 hp'.le]
    linarith only [z,mul_nonneg low d1]
  · obtain ⟨f,g⟩ := excess hp pq s kp hl lq size hd low (by linarith)
    apply add_nonneg <;> apply sub_nonneg.mpr
    · rw [le_div_iff₀ hk',mul_comm]
      exact f
    · rw [le_div_iff₀ hp']
      linarith only [sq_nonneg (D-d),mul_le_mul_of_nonneg_right g (show 0 ≤ D by exact sub_nonneg.mpr high)]

end
end TetraStereo.Four
