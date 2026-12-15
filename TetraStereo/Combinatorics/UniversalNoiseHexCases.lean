import TetraStereo.Combinatorics.HexagonStrip
import Mathlib.Tactic.FinCases

/-!
# Three exact witnesses for the squared diagonals of a six-ring

The two equilateral triangles are the alternating sites mᵢ ± uᵢ.
Coordinates are supplied at bond length two, then rescaled to unit
length. All distances here are squared.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def Pattern (q : ℝ) (m u : Fin 3 → V) (a b c : ℝ) : Prop :=
  (∀ i j : Fin 3, i ≠ j →
    ‖(m i+u i)-(m j+u j)‖^2 = q ∧ ‖(m i-u i)-(m j-u j)‖^2 = q ∧
    ‖(m i+u i)-(m j-u j)‖^2 = 1) ∧
  4*‖u 0‖^2=a ∧ 4*‖u 1‖^2=b ∧ 4*‖u 2‖^2=c

private theorem norm_sq (p : V) : ‖p‖^2 = p 0^2 + p 1^2 + p 2^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [Fin.sum_univ_succ]
  ring

private theorem witness {q : ℝ} (m u : Fin 3 → V) {a b c : ℝ}
    (localData : ∀ i j : Fin 3, i ≠ j →
      ‖(m i+u i)-(m j+u j)‖^2 = 4*q ∧ ‖(m i-u i)-(m j-u j)‖^2 = 4*q ∧
      ‖(m i+u i)-(m j-u j)‖^2 = 4)
    (diag : ‖u 0‖^2 = a ∧ ‖u 1‖^2 = b ∧ ‖u 2‖^2 = c) :
    ∃ m u, Pattern q m u a b c := by
  let r := (2:ℝ)⁻¹
  have scale (p : V) : ‖r • p‖^2 = (4:ℝ)⁻¹ * ‖p‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    norm_num [r]
  refine ⟨fun i => r • m i,fun i => r • u i,?_,?_⟩
  · intro i j ne
    obtain ⟨x,y,z⟩ := localData i j ne
    simp only [← smul_add,← smul_sub,scale,x,y,z]
    constructor <;> [ring; constructor <;> ring]
  simp only [scale,diag.1,diag.2.1,diag.2.2]
  constructor <;> [ring; constructor <;> ring]

variable {q : ℝ}

private theorem chair_coords (A B S : ℝ) (ha : A^2 = 4*q/3) (hb : B^2 = 1-q/3)
    (hs : S^2 = q) : ∃ m u, Pattern q m u (q+1) (q+1) (q+1) := by
  let u : Fin 3 → V := ![!₂[A,0,B],!₂[-A/2,S,B],!₂[-A/2,-S,B]]
  apply witness (fun _ => 0) u
  · intro i j ne
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals simp [u,norm_sq]
    all_goals repeat' apply And.intro
    all_goals linarith only [ha,hb,hs]
  simp [u,norm_sq]
  repeat' apply And.intro
  all_goals linarith only [ha,hb,hs]

theorem chair (lo : 1 < q) (hi : q < 3) :
    ∃ m u, Pattern q m u (q+1) (q+1) (q+1) := by
  apply chair_coords (Real.sqrt (4*q/3)) (Real.sqrt (1-q/3)) (Real.sqrt q)
  all_goals
    apply Real.sq_sqrt
    linarith only [lo,hi]

private theorem boat_coords (s h : ℝ) (hs : s^2 = q) (hh : h^2 = q*(3-q)) :
    ∃ m u, Pattern q m u (q+1) (q+1) ((q-1)^2) := by
  let m : Fin 3 → V := ![0,0,!₂[0,0,h]]
  let u : Fin 3 → V := ![!₂[-1,s,0],!₂[-1,-s,0],!₂[q-1,0,0]]
  apply witness m u
  · intro i j ne
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals simp [m,u,norm_sq]
    all_goals repeat' apply And.intro
    all_goals linarith only [hs,hh]
  simp [u,norm_sq,hs,add_comm]

theorem boat (lo : 1 < q) (hi : q < 3) :
    ∃ m u, Pattern q m u (q+1) (q+1) ((q-1)^2) := by
  have pos : 0 < q := zero_lt_one.trans lo
  apply boat_coords (Real.sqrt q) (Real.sqrt (q*(3-q)))
  · exact Real.sq_sqrt pos.le
  exact Real.sq_sqrt (mul_nonneg pos.le (sub_nonneg.mpr hi.le))

private theorem twist_coords (k A B H D : ℝ) (ha : A^2 = q+1+k/2)
    (hb : B^2 = q-k/2) (hh : H^2 = k/2) (hd : D^2 = 1-k/2) (had : A*D = q-1) :
    ∃ m u, Pattern q m u (q+1+k/2) (q+1-k) (q+1-k) := by
  let m : Fin 3 → V := ![0,!₂[0,0,H],!₂[0,0,-H]]
  let u : Fin 3 → V := ![!₂[A,0,0],!₂[-D,B,0],!₂[-D,-B,0]]
  apply witness m u
  · intro i j ne
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals simp [m,u,norm_sq]
    all_goals repeat' apply And.intro
    all_goals linarith only [ha,hb,hh,hd,had]
  simp [u,norm_sq,ha,hb,hd]
  ring

/-- The upper angle bound is redundant here once the stated root is supplied. -/
theorem twist (lo : 1 < q) (_hi : q < 3) {k : ℝ}
    (hk : 0 < k) (uk : k < 2) (eq : k^2+2*q*k+4*q^2 = 12*q) :
    ∃ m u, Pattern q m u (q+1+k/2) (q+1-k) (q+1-k) := by
  let A := Real.sqrt (q+1+k/2)
  let D := Real.sqrt (1-k/2)
  have ha : A^2 = q+1+k/2 := Real.sq_sqrt (by linarith only [lo,hk])
  have hd : D^2 = 1-k/2 := Real.sq_sqrt (by linarith only [uk])
  apply twist_coords k A (Real.sqrt (q-k/2)) (Real.sqrt (k/2)) D ha
  · exact Real.sq_sqrt (by linarith only [lo,uk])
  · exact Real.sq_sqrt (by linarith only [hk])
  · exact hd
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (sub_nonneg.mpr lo.le)).mp
  rw [mul_pow,ha,hd]
  linarith only [eq]

assert_kernel_only chair
assert_kernel_only boat
assert_kernel_only twist
end
end TetraStereo.Combinatorics.Universal.Noise.Hex
