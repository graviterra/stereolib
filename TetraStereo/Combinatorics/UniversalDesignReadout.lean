import TetraStereo.Combinatorics.UniversalDesignRays
import TetraStereo.Combinatorics.UniversalDesignDegree

/-!
# What one excluded endocyclic reading can specify

These are the local coordinates in the frame of the angular construction.
The right ligand has x-coordinate 1.20 t and its departure from the
alkene is (1.20 t, 0.90, 0). The marker has fixed height 2.10.
-/
noncomputable section
namespace TetraStereo.Combinatorics.Universal.Design.Readout
open HexagonStrip UniversalStereo Rays
open scoped InnerProductSpace

theorem pin {q : V} {t : ℝ} (h : dir q (P t)) (x y z : ℝ) :
    ortho (d x y z) q ↔ x = z*t := by
  rw [ortho_right h,P,eq_zero]
  change x*1 + y*0 + z*(-t) = 0 ↔ _
  constructor <;> intro e <;> linarith

theorem pendant {q : V} {t : ℝ} (h : dir q (P t)) (x y r : ℝ)
    (hr : 0 < r) (he : 21*t = 10*r)
    (hp : ortho (d x y (21/10)) q) :
    ‖d x y (21/10) - d 0 y (21/10)‖ = r := by
  have ex := (pin h ..).mp hp
  have : x = r := by linarith
  rw [this]
  let v := d r y (21/10) - d 0 y (21/10)
  have hv : ‖v‖^2 = r^2 := by
    rw [← real_inner_self_eq_norm_sq]
    rw [PiLp.inner_apply]
    simp [v,d,Fin.sum_univ_succ,sq]
  change ‖v‖ = r
  nlinarith [norm_nonneg v]

def reading (g : Geometry) (t : ℝ) :=
  Alkene g (d 0 (67/50) 0) (d (6/5) (-9/10) 0) (d (6/5*t) (9/10) 0)

theorem reading_iff (g : Geometry) (t : ℝ) :
    reading g t ↔ g.sense.accepts t := by
  have third (a b c : ℝ) : ![a,b,c] (2 : Fin 3) = c := rfl
  cases g <;>
    norm_num [reading,alkene_iff,d,det,cp,PiLp.inner_apply,Fin.sum_univ_succ,
      third,Geometry.sense,Sense.accepts]
  constructor <;> intro e <;> linarith

def admitted (g : Geometry) (a : ℝ) :=
  ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ reading g t ∧ 0 < a^2 + 1 + t

theorem always (a : ℝ) : admitted .Z a :=
  ⟨1,Or.inl rfl,(reading_iff ..).mpr one_pos,by nlinarith [sq_nonneg a]⟩

theorem except (a : ℝ) : admitted .E a ↔ a ≠ 0 := by
  constructor
  · rintro ⟨t,h,e,f⟩
    have : t < 0 := (reading_iff ..).mp e
    rcases h with rfl|rfl
    · linarith
    rintro rfl
    norm_num at f
  intro ha
  exact ⟨-1,Or.inr rfl,(reading_iff ..).mpr (neg_lt_zero.mpr one_pos),
    by linarith [sq_pos_of_ne_zero ha]⟩

def onlyZ (a : ℝ) := admitted .Z a ∧ ¬ admitted .E a

theorem onlyZ_iff (a : ℝ) : onlyZ a ↔ a = 0 := by
  simp [onlyZ,always,except]

def squares (r : ℝ) : ℕ → ℝ
  | 0 => r
  | k+1 => (squares r k)^2

theorem squares_eq (r : ℝ) (k : ℕ) : squares r k = r^(2^k) := by
  induction k with
  | zero => simp [squares]
  | succ k ih => rw [squares,ih,Degree.square_step]

theorem forcing {k : ℕ} (hk : 0 < k) :
    ∃ r : ℝ, 1 < r ∧ r < 2 ∧ (minpoly ℚ r).natDegree = 2^k ∧
      ∀ x : ℝ, 0 < x → (onlyZ (squares x k - 2) ↔ x = r) := by
  obtain ⟨r,h,g,e,d,u⟩ := Degree.double hk
  refine ⟨r,h,g,d,fun x hx => ?_⟩
  rw [onlyZ_iff,squares_eq,sub_eq_zero]
  exact ⟨u x hx,fun he => he.symm ▸ e⟩

theorem precision (x : ℝ) (k : ℕ) :
    onlyZ (squares 2 k * (x-1) - 1) ↔ x = 1 + 1 / (2:ℝ)^(2^k) := by
  rw [onlyZ_iff,squares_eq,sub_eq_zero,← sub_eq_iff_eq_add',eq_div_iff (by positivity),mul_comm]

assert_kernel_only pin
assert_kernel_only pendant
assert_kernel_only reading_iff
assert_kernel_only always
assert_kernel_only except
assert_kernel_only onlyZ_iff
assert_kernel_only squares_eq
assert_kernel_only forcing
assert_kernel_only precision
end TetraStereo.Combinatorics.Universal.Design.Readout
