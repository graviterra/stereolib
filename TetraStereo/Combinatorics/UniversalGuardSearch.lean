import TetraStereo.Combinatorics.UniversalGuardAttain
import TetraStereo.Combinatorics.UniversalGuardFarey
import TetraStereo.Combinatorics.UniversalGuardDigits

/-! # A bounded integer search for the largest visible critical length -/
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge

structure Endpoints where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

namespace Endpoints
variable (s : Endpoints) (D : ℕ)

noncomputable def y := ratio s.a s.b
noncomputable def z := ratio s.c s.d
noncomputable def best := max s.y s.z⁻¹

structure Good : Prop where
  b0 : 0 < s.b
  ba : s.b < s.a
  d0 : 0 < s.d
  dc : s.d < s.c
  aD : s.a < D
  cD : s.c < D
  det : (s.b:ℤ)*s.c-s.a*s.d = 1
  low : s.y < 1
  high : 1 < s.z
  start : 4/5 ≤ s.y

def step : Endpoints :=
  if 2^(s.a+s.c) < 5^(s.b+s.d) then ⟨s.a+s.c,s.b+s.d,s.c,s.d⟩
  else ⟨s.a,s.b,s.a+s.c,s.b+s.d⟩

def run (s : Endpoints) (D : ℕ) : ℕ → Endpoints
  | 0 => s
  | k+1 => if s.a+s.c < D then run s.step D k else s

def startPair : Endpoints := ⟨2,1,3,1⟩

theorem initial (h : 4 ≤ D) : startPair.Good D := by
  constructor <;> norm_num [startPair,y,z,ratio] <;> omega

theorem join :
    s.y*s.z = (2:ℝ)^(s.a+s.c)/5^(s.b+s.d) := by
  simp only [y,z,ratio,zpow_natCast,pow_add,div_mul_div_comm]

variable {s D}

theorem Good.next (h : s.Good D) (room : s.a+s.c < D) :
    s.step.Good D ∧ s.a+s.c < s.step.a+s.step.c := by
  have y0 : 0 < s.y := by linarith [h.start]
  have up : s.y < s.y*s.z := by nlinarith [h.high]
  have j (x y : ℕ) : ratio x y = (2:ℝ)^x/5^y := by simp [ratio]
  have a0 := h.ba
  have bp := h.b0
  have c0 := h.dc
  unfold step
  split
  next e =>
    have low : s.y*s.z < 1 := by
      rw [join,div_lt_one (by positivity)]
      exact_mod_cast e
    refine ⟨⟨by dsimp; omega,by dsimp; omega,h.d0,h.dc,room,h.cD,?_,?_,h.high,?_⟩,by dsimp; omega⟩
    · dsimp
      linarith only [h.det]
    · simpa only [y,j,← join] using low
    · rw [y,j]
      exact h.start.trans (by rw [join] at up; exact up.le)
  next e =>
    have diff : 2^(s.a+s.c) ≠ (5:ℕ)^(s.b+s.d) := by
      intro eq
      have dv : 2 ∣ 5^(s.b+s.d) := eq ▸ dvd_pow (dvd_refl 2) (by omega)
      exact ((show Odd (5:ℕ) by decide).pow).not_two_dvd_nat dv
    have high : 1 < s.y*s.z := by
      rw [join,one_lt_div (by positivity)]
      exact_mod_cast (lt_of_le_of_ne (le_of_not_gt e) diff.symm)
    refine ⟨⟨h.b0,h.ba,by dsimp; omega,by dsimp; omega,h.aD,room,?_,h.low,?_,h.start⟩,by dsimp; omega⟩
    · dsimp
      linarith only [h.det]
    · rw [z,j]
      rwa [join] at high

theorem Good.run_spec (h : s.Good D) {k : ℕ} (fuel : D ≤ s.a+s.c+k) :
    (s.run D k).Good D ∧ D ≤ (s.run D k).a+(s.run D k).c := by
  induction k generalizing s with
  | zero => exact ⟨h,by rw [run]; omega⟩
  | succ k ih =>
    rw [run]
    split
    next e =>
      obtain ⟨g,t⟩ := h.next e
      exact ih g (by omega)
    next e => exact ⟨h,by omega⟩

theorem Good.maximum (h : s.Good D) (stop : D ≤ s.a+s.c)
    {r t : ℝ} (hi : r < 1) (hr : Grid D r) (ht : Grid D t)
    (e : r^2+2*t*r = 1) : r ≤ s.best := by
  by_contra! ne
  obtain ⟨l,u⟩ := max_lt_iff.mp ne
  have lo : 1/2 < r := by linarith [h.start]
  obtain ⟨A,B,p,q,g⟩ := digits lo hi hr ht e
  have v : 1/r < s.z := by
    rw [← one_div] at u
    exact (one_div_lt (by linarith : 0 < r) (by linarith [h.high] : 0 < s.z)).mpr u
  have sum := shield (a:=s.a) (b:=s.b) (c:=s.c) (d:=s.d) (B:=B)
    (by exact_mod_cast (h.b0.trans h.ba)) (by exact_mod_cast (h.d0.trans h.dc))
    h.det hi (by linarith) l v le_rfl hi p g
  omega

theorem Good.reached (h : s.Good D) :
    0 < s.best ∧ s.best < 1 ∧ Grid D s.best ∧ Grid D (critical s.best) := by
  have y0 : 0 < s.y := by linarith [h.start]
  have z0 : 0 < s.z := by linarith [h.high]
  have z1 : s.z⁻¹ < 1 := by rw [← one_div,div_lt_one z0]; exact h.high
  unfold best
  rcases le_total s.z⁻¹ s.y with l|l
  · rw [max_eq_left l]
    exact ⟨y0,h.low,attainable h.b0 h.ba h.aD y0 h.low (Or.inl rfl)⟩
  rw [max_eq_right l]
  exact ⟨inv_pos.mpr z0,z1,attainable h.d0 h.dc h.cD (inv_pos.mpr z0) z1
    (Or.inr (inv_inv _))⟩

def solve (D : ℕ) := startPair.run D D

theorem optimal (h : 4 ≤ D) :
    IsGreatest {r : ℝ | 0 < r ∧ r < 1 ∧ Grid D r ∧
      ∃ t, Grid D t ∧ r^2+2*t*r = 1} (solve D).best := by
  obtain ⟨g,w⟩ := (initial D h).run_spec (k:=D) (by omega)
  obtain ⟨p,u,a,b⟩ := g.reached
  refine ⟨⟨p,u,a,_,b,(critical_iff p).mp rfl⟩,?_⟩
  rintro r ⟨_,hi,hr,t,ht,e⟩
  exact g.maximum w hi hr ht e

assert_kernel_only initial
assert_kernel_only Good.next
assert_kernel_only Good.run_spec
assert_kernel_only Good.maximum
assert_kernel_only Good.reached
assert_kernel_only optimal
end Endpoints
end TetraStereo.Combinatorics.Universal.Guard.Bridge
