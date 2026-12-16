import TetraStereo.Combinatorics.FourBase

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {z : Grid p q} {K : Finset (Fin p)} {L : Finset (Fin q)}

theorem lower (hz : Legal z) (h : Near z K) (size : 2*K.card ≤ p)
    (pq : p < q) {a : ℝ} (ha : 2*a = mass z + K.card*(q:ℝ)-limit p q) :
    a^2/K.card+(mass z-a)^2/((p:ℝ)-K.card) ≤ energy z := by
  have k : 0 < (K.card:ℝ) := by exact_mod_cast h.lo
  have r : (K.card:ℝ) < p := by exact_mod_cast h.hi
  have kp : 2*(K.card:ℝ) ≤ p := by exact_mod_cast size
  have pp : (p:ℝ) < q := by exact_mod_cast pq
  have side : 0 < K.card*(q:ℝ)-limit p q := by
    have k1 : 1 ≤ (K.card:ℝ) := by exact_mod_cast h.lo
    unfold limit
    nlinarith
  let u := a/K.card
  let v := (mass z-a)/((p:ℝ)-K.card)
  have uv : v ≤ u := by
    apply (div_le_div_iff₀ (sub_pos.mpr r) k).mpr
    linarith only [mul_nonneg (sub_nonneg.mpr kp) hz.mass,
      mul_pos (lt_trans k r) side, congrArg (fun t => (p:ℝ)*t) ha]
  have sa : a < ∑ i ∈ K, row z i := by
    have t := h.close
    unfold loss at t
    linarith
  have tangent (s : Finset (Fin p)) (t : ℝ) :
      2*t*(∑ i ∈ s, row z i) - s.card*t^2 ≤ ∑ i ∈ s, row z i^2 := by
    simpa only [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] using
      sum_le_sum (s := s) (fun i _ => (show 2*t*row z i-t^2 ≤ row z i^2 by
        nlinarith only [sq_nonneg (row z i-t)]))
  have h1 := tangent K u
  have h2 := tangent Kᶜ v
  rw [card_compl,Fintype.card_fin,Nat.cast_sub h.hi.le] at h2
  have T : ∑ i ∈ Kᶜ, row z i = mass z - ∑ i ∈ K, row z i := by
    rw [mass,← sum_add_sum_compl K (row z),add_sub_cancel_left]
  rw [T] at h2
  have eu : 2*u*a-K.card*u^2 = a^2/K.card := by dsimp [u]; field_simp; ring
  have ev : 2*v*(mass z-a)-((p:ℝ)-K.card)*v^2 = (mass z-a)^2/((p:ℝ)-K.card) := by
    have : 0 < (p:ℝ)-K.card := sub_pos.mpr r
    dsimp [v]
    field_simp
    ring
  rw [energy,← sum_add_sum_compl K (fun i => row z i ^ 2)]
  linarith only [h1,h2,eu,ev,mul_nonneg (sub_nonneg.mpr uv) (sub_nonneg.mpr sa.le)]

def part (z : Grid p q) (L : Finset (Fin q)) (i : Fin p) := ∑ j ∈ L, z i j

theorem split_row (z : Grid p q) (L : Finset (Fin q)) (i : Fin p) :
    part z L i + part z Lᶜ i = row z i := sum_add_sum_compl L _
theorem part_nonneg (hz : Legal z) (L : Finset (Fin q)) (i : Fin p) :
    0 ≤ part z L i := sum_nonneg fun j _ => (hz i j).1
theorem part_le (hz : Legal z) (L : Finset (Fin q)) (i : Fin p) :
    part z L i ≤ L.card := by
  simpa using sum_le_sum (s := L) (fun j _ => (hz i j).2)

theorem parts_loss (z : Grid p q) (L : Finset (Fin q)) :
    loss (tr z) L = (∑ i, part z Lᶜ i) + ∑ i, ((L.card:ℝ)-part z L i) := by
  have e : ∑ j ∈ L, row (tr z) j = ∑ i, part z L i := by
    unfold row tr part
    rw [sum_comm]
  have f : (∑ i, part z L i)+(∑ i, part z Lᶜ i) = mass z := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => split_row _ _ _
  rw [loss,mass_tr,e,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  linarith

theorem contrast (hz : Legal z) (h : Near (tr z) L) (i j : Fin p) :
    row z i-row z j < limit p q := by
  have a := h.close
  rw [parts_loss,show limit q p = limit p q by unfold limit; ring] at a
  have g := single_le_sum (f := part z Lᶜ) (fun k _ => part_nonneg hz _ k) (mem_univ i)
  have t := single_le_sum (f := fun k => (L.card:ℝ)-part z L k)
    (fun k _ => sub_nonneg.mpr (part_le hz _ k)) (mem_univ j)
  linarith only [a,g,t,split_row z L i,split_row z L j,part_le hz L i,part_nonneg hz Lᶜ j]

theorem upper (hz : Legal z) (h : Near (tr z) L)
    {b : ℝ} (hb : 2*b = mass z - L.card*(p:ℝ)+limit p q) :
    energy z < L.card*mass z+(L.card+b)*b := by
  let d := part z Lᶜ
  let s := ∑ i, d i
  have e : ∑ j ∈ Lᶜ, row (tr z) j = s := by
    unfold row tr s d part
    rw [sum_comm]
  have eq : loss (tr z) L = 2*s - mass z + L.card*(p:ℝ) := by
    have u : (∑ j ∈ L, row (tr z) j) + s = mass z := by
      rw [← e, sum_add_sum_compl]
      exact mass_tr z
    rw [loss,mass_tr]
    linarith
  have a := h.close
  rw [eq,show limit q p = limit p q by unfold limit; ring] at a
  have sb : s < b := by linarith
  have ds : ∀ i, 0 ≤ d i := fun i => part_nonneg hz _ i
  have sp : 0 ≤ s := sum_nonneg fun i _ => ds i
  have l : 0 < (L.card:ℝ) := by exact_mod_cast h.lo
  calc
    _ ≤ ∑ i, (L.card*row z i+((L.card:ℝ)+s)*d i) := by
      refine sum_le_sum fun i _ => ?_
      have m : d i ≤ s := single_le_sum (f := d) (fun k _ => ds k) (mem_univ i)
      have c : row z i ≤ L.card+d i := by
        rw [← split_row z L i]
        exact add_le_add_left (part_le hz L i) _
      linarith only [mul_le_mul_of_nonneg_right c (hz.pos i),
        mul_le_mul_of_nonneg_right (c.trans (add_le_add_right m _)) (ds i)]
    _ = L.card*mass z+(L.card+s)*s := by rw [sum_add_distrib,← mul_sum,← mul_sum]; rfl
    _ < _ := by nlinarith only [mul_pos (sub_pos.mpr sb) (show 0 < L.card+s+b by linarith)]

end
end TetraStereo.Four
