import TetraStereo.Combinatorics.FourEnergy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {x y : Grid p q} {K : Finset (Fin p)} {L : Finset (Fin q)}

private theorem peak (hp : 2 ≤ p) (hy : Legal y) (hx : Near x K)
    (h : Near (tr y) L) (k : K.card = 1) (w : mass x = mass y) :
    ∃ i, ∀ j, row y j < row x i := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp k
  refine ⟨i, fun j => ?_⟩
  have hit := hx.close
  simp only [loss,card_singleton,Nat.cast_one,one_mul,sum_singleton,limit] at hit
  have m : part y Lᶜ j ≤ ∑ i, part y Lᶜ i :=
    single_le_sum (f := part y Lᶜ) (fun i _ => part_nonneg hy _ i) (mem_univ j)
  have e : ∑ i, part y Lᶜ i = mass y - ∑ j ∈ L, row (tr y) j := by
    have g : ∑ i, part y Lᶜ i = ∑ j ∈ Lᶜ, row (tr y) j := by
      unfold part row tr
      rw [sum_comm]
    rw [g,← mass_tr y]
    exact eq_sub_of_add_eq (by rw [add_comm]; exact sum_add_sum_compl L _)
  have a := h.close
  rw [loss,mass_tr,limit] at a
  have s := mul_nonneg (show (0:ℝ) ≤ (p:ℝ)-2 by exact sub_nonneg.mpr (by exact_mod_cast hp))
    (show (0:ℝ) ≤ (L.card:ℝ)-1 by exact sub_nonneg.mpr (by exact_mod_cast h.lo))
  linarith only [hit,w,m,e,a,s,part_le hy L j,split_row y L j]

private theorem two (x : Grid 2 q) (t : ℝ) :
    (t-row x 0)*(t-row x 1) =
      t^2-mass x*t+(mass x^2-energy x)/2 := by
  simp [mass,energy,Fin.sum_univ_succ]
  ring

private theorem three (x : Grid 3 q) (t : ℝ) :
    (t-row x 0)*(t-row x 1)*(t-row x 2) =
      t^3-mass x*t^2+(mass x^2-energy x)*t/2-
      (mass x^3-3*mass x*energy x+2*cube x)/6 := by
  simp [mass,energy,cube,Fin.sum_univ_succ]
  ring

private theorem spread3 (a b c E : ℝ) (e : 0 ≤ E)
    (u : |a-b| ≤ E) (v : |a-c| ≤ E) (w : |b-c| ≤ E) :
    3*(a^2+b^2+c^2) ≤ (a+b+c)^2+2*E^2 := by
  have t : |a-b|+|a-c|+|b-c| ≤ 2*E := by
    simp only [abs_le] at u v w
    rcases abs_choice (a-b) with e|e <;> rcases abs_choice (a-c) with f|f <;>
      rcases abs_choice (b-c) with g|g <;> linarith
  have f (x : ℝ) (h : |x| ≤ E) : x^2 ≤ E * |x| := by
    simpa only [← sq,sq_abs] using mul_le_mul_of_nonneg_right h (abs_nonneg x)
  linarith only [f _ u,f _ v,f _ w,mul_le_mul_of_nonneg_left t e]

private theorem balanced_three {x y : Grid 3 q} {K : Finset (Fin 3)}
    (pq : 3 < q) (hx : Legal x) (hy : Legal y) (a : Near x K)
    (b : Near (tr y) L) (k : K.card = 1) (w : mass x = mass y)
    (bal : 2 * mass x = (3:ℝ)*q) (c : energy x = energy y) : False := by
  have hq : (4:ℝ) ≤ q := by exact_mod_cast (show 4 ≤ q by omega)
  have bound (i j : Fin 3) : |row y i - row y j| ≤ limit 3 q :=
    abs_le.mpr ⟨by linarith only [contrast hy b j i],(contrast hy b i j).le⟩
  have est : 3*energy y ≤ mass y ^2 + 2*limit 3 q ^2 := by
    have v := spread3 _ _ _ _ (show 0 ≤ limit 3 q by unfold limit; push_cast; linarith)
      (bound 0 1) (bound 0 2) (bound 1 2)
    simpa [energy,mass,Fin.sum_univ_succ,add_assoc] using v
  have t := lower hx a (by omega) pq (a := (q:ℝ)-1/4)
    (by rw [k,limit]; push_cast; linarith)
  have wx : mass x = 3*(q:ℝ)/2 := by linarith
  rw [← w,← c,wx,limit] at est
  rw [k,wx] at t
  push_cast at t est
  nlinarith only [t,est,hq,sq_nonneg ((q:ℝ)-4)]

theorem small (hp : 2 ≤ p) (sm : p ≤ 3) (pq : p < q) (hx : Legal x) (hy : Legal y)
    (a : Near x K) (b : Near (tr y) L) (size : 2*K.card ≤ p)
    (w : mass x = mass y) (c : energy x = energy y)
    (d : 2*mass x ≠ (p:ℝ)*q → cube x = cube y) : False := by
  have k : K.card = 1 := by have := a.lo; omega
  obtain ⟨i,g⟩ := peak hp hy a b k w
  rcases (show p = 2 ∨ p = 3 by omega) with rfl|rfl
  · have he : 0 < (row x i-row y 0)*(row x i-row y 1) := mul_pos
      (sub_pos.mpr (g _)) (sub_pos.mpr (g _))
    rw [two,← w,← c,← two] at he
    fin_cases i <;> try norm_num at he
  · by_cases h : 2 * mass x = (↑(3:ℕ):ℝ)*q
    · exact balanced_three pq hx hy a b k w (by simpa using h) c
    have he : 0 < (row x i-row y 0)*(row x i-row y 1)*(row x i-row y 2) :=
      mul_pos (mul_pos (sub_pos.mpr (g _)) (sub_pos.mpr (g _))) (sub_pos.mpr (g _))
    rw [three,← w,← c,← d h,← three] at he
    fin_cases i
    · norm_num at he
    · norm_num at he
    · change 0 < (_:ℝ) * (row x 2 - row x 2) at he
      simp at he

end
end TetraStereo.Four
