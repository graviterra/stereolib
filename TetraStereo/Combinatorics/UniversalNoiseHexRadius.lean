import TetraStereo.Combinatorics.UniversalNoiseHexGap
import TetraStereo.Combinatorics.UniversalNoiseReadings

/-! # Optimal identification from three noisy opposite squared distances

A free zero point is fitted separately in each possible explanation,
but is shared across all three channels of that explanation.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex
open HexagonStrip Set
noncomputable section

def family (q : ℝ) (shift chair : Bool) := {z : Reading |
  ∃ v : Reading, (if chair then v = center q else v ∈ flexible q) ∧
    ∃ b : ℝ, (shift = false → b = 0) ∧ (fun i => v i + b) = z}

def collision (q r : ℝ) (t : ℕ) (shift : Bool) :=
  ∃ x ∈ family q shift true, ∃ y ∈ family q shift false, ¬ Far t (fun _ => r) x y

def critical (q : ℝ) (shift : Bool) := if shift then width q / 4 else General.k q / 2

theorem near_iff (r : ℝ) (x y : Reading) :
    ¬ Far 0 (fun _ => r) x y ↔ ∀ i, |x i-y i| ≤ 2*r := by
  simp [Far,Finset.ext_iff]

variable {q r : ℝ} {t : ℕ} (lo : 1 < q) (hi : q < 3)
include lo hi

theorem critical_pos (shift : Bool) : 0 < critical q shift := by
  unfold critical
  split
  · exact div_pos (width_pos lo hi) (by norm_num)
  exact div_pos (General.k_pos lo hi) (by norm_num)

theorem lower_collision (shift : Bool) (h : collision q r 0 shift) :
    critical q shift ≤ r := by
  obtain ⟨_,⟨x,hx,s,hs,rfl⟩,_,⟨y,hy,u,hu,rfl⟩,bad⟩ := h
  change x = center q at hx
  change y ∈ flexible q at hy
  subst x
  have near := (near_iff _ _ _).mp bad
  cases shift with
  | false =>
    obtain ⟨i,g⟩ := short_chord lo hi hy
    have b := (abs_le.mp (near i)).2
    simp only [hs rfl,hu rfl,add_zero,center] at b
    change General.k q / 2 ≤ r
    linarith only [b,g]
  | true =>
    obtain ⟨i,j,g⟩ := range_chord lo hi hy
    have bi := abs_le.mp (near i)
    have bj := abs_le.mp (near j)
    simp only [center] at bi bj
    have b : |y i-y j| ≤ 4*r := abs_le.mpr ⟨by linarith,by linarith⟩
    change width q / 4 ≤ r
    linarith only [b,g]

theorem hit_collision (shift : Bool) (hr : critical q shift ≤ r) :
    collision q r 0 shift := by
  refine ⟨_,⟨center q,rfl,0,fun _ => rfl,rfl⟩,?_⟩
  cases shift with
  | false =>
    change General.k q / 2 ≤ r at hr
    refine ⟨_,⟨_,twist_mem lo hi,0,fun _ => rfl,rfl⟩,(near_iff _ _ _).mpr ?_⟩
    intro i
    fin_cases i <;> simp [center,abs_le] <;> constructor <;>
      linarith only [hr,General.k_pos lo hi]
  | true =>
    change width q / 4 ≤ r at hr
    refine ⟨_,⟨_,boat_mem lo hi,width q/2,by simp,rfl⟩,(near_iff _ _ _).mpr ?_⟩
    intro i
    fin_cases i <;> simp [center,abs_le] <;> constructor <;>
      linarith only [hr,width_pos lo hi]

theorem one_fault (shift : Bool) (hr : 0 ≤ r) (ht : 0 < t) :
    collision q r t shift := by
  refine ⟨_,⟨center q,rfl,0,fun _ => rfl,rfl⟩,_,⟨_,boat_mem lo hi,0,fun _ => rfl,rfl⟩,?_⟩
  unfold Far
  rw [not_lt]
  apply le_trans (b := ({2} : Finset (Fin 3)).card) (Finset.card_le_card _) (by simp; omega)
  intro i h
  have e := (Finset.mem_filter.mp h).2
  fin_cases i <;> simp [center] at * <;> linarith

theorem collision_iff (shift : Bool) (hr : 0 ≤ r) :
    collision q r t shift ↔ 0 < t ∨ critical q shift ≤ r := by
  rcases Nat.eq_zero_or_pos t with h|h
  · subst t
    rw [show (0 < (0:ℕ)) = False by decide,false_or]
    exact ⟨lower_collision lo hi shift,hit_collision lo hi shift⟩
  exact iff_of_true (one_fault lo hi shift hr h) (.inl h)

theorem sharp (shift : Bool) (hr : 0 ≤ r) :
    (∃ d : Reading → Bool,
      (∀ a ∈ family q shift true, ∀ z, Fits t (fun _ => r) a z → d z = true) ∧
      (∀ b ∈ family q shift false, ∀ z, Fits t (fun _ => r) b z → d z = false)) ↔
    t = 0 ∧ r < critical q shift := by
  rw [decode_iff _ _ _ _ (fun _ => hr)]
  have g := not_congr (collision_iff (t:=t) lo hi shift hr)
  simpa only [collision,not_exists,not_and,not_not,not_or,not_lt,not_le,
    Nat.le_zero] using g

assert_kernel_only near_iff
assert_kernel_only critical_pos
assert_kernel_only lower_collision
assert_kernel_only hit_collision
assert_kernel_only one_fault
assert_kernel_only collision_iff
assert_kernel_only sharp
end
end TetraStereo.Combinatorics.Universal.Noise.Hex
