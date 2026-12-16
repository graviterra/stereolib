import TetraStereo.Combinatorics.UniversalMolFluxDepthRingShellParam

/-!
# The opening and closing edges of the left rail

The closing projection reaches an inner segment only at its own
start. At the opening, the depth equation forces equal or
complementary local parameters. Apart from the shared vertex, the
abscissa then forces the parameter 3/5 on the opening edge. The
ordinate at that parameter is too low for any inner segment.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring
open HexagonStrip
variable {n i j : ℕ} {z : Profile} {s t : ℝ}

theorem shell_first_xy (hn : 0 < n) (z : Profile) (s : ℝ) :
    arc (place n z) 0 false s 0 = 2-3*s ∧
    arc (place n z) 0 false s 1 = -s := by
  have e : 1 ≠ top n := by unfold top; omega
  norm_num [arc,place,lift,drawing,side,e]
  ring

theorem shell_last_xy (hn : 0 < n) (z : Profile) (s : ℝ) :
    arc (place n z) (2*n) false s 0 = 1+s ∧
    arc (place n z) (2*n) false s 1 = n+s*(n+1) := by
  have a : drawing n (2*n) false = (1,(n:ℝ)) := by
    have m : (2*n+1)/2 = n := by omega
    simp [drawing,side,top,show 2*n ≠ 0 by omega,m]
  have b : drawing n (2*n+1) false = (2,((2*n+1:ℕ):ℝ)) := by simp [drawing,top]
  simp [arc,place,lift,a,b]
  ring_nf
  simp

theorem shell_inner_xy (hi : 1 ≤ i) (last : i < 2*n) (z : Profile) (t : ℝ) :
    let a := (((i+1)/2 : ℕ) : ℝ)
    (arc (place n z) i false t 0 = -1+2*t ∧
      arc (place n z) i false t 1 = -a+2*a*t) ∨
    (arc (place n z) i false t 0 = 1-2*t ∧
      arc (place n z) i false t 1 = a-(2*a+1)*t) := by
  have x : ¬ (i = 0 ∨ i = top n) := by unfold top; omega
  have y : ¬ (i+1 = 0 ∨ i+1 = top n) := by unfold top; omega
  simp only [arc,place,lift,drawing,if_neg x,if_neg y,Bool.false_eq_true,↓reduceIte,
    PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  by_cases odd : i % 2 = 1
  · left
    have a : (i+1+1)/2 = (i+1)/2 := by omega
    have b : (i+1) % 2 ≠ 1 := by omega
    simp [side,odd,b,a]
    constructor <;> ring
  right
  have a : (i+1+1)/2 = (i+1)/2 + 1 := by omega
  have b : (i+1) % 2 = 1 := by omega
  simp [side,odd,b,a]
  constructor <;> ring

private theorem high (hn : 0 < n) (z : Profile) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 < arc (place n z) (2*n) false s 1 := by
  rw [(shell_last_xy hn z s).2]
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  exact add_pos_of_pos_of_nonneg hnR (mul_nonneg hs.1 (by positivity))

theorem shell_opening (hn : 0 < n) (u : units n z) (hj : j < top n)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (eq : arc (place n z) 0 false s = arc (place n z) j false t) :
    (0:ℝ) + s = (j:ℝ) + t := by
  have zero : 0 < top n := by unfold top; omega
  by_cases same : j = 0
  · subst j
    simp [shell_same u zero eq]
  have ⟨x,y⟩ := shell_first_xy hn z s
  rw [eq] at x y
  by_cases endpt : j = 2*n
  · subst j
    linarith [high hn z ht,hs.1]
  by_cases atEnd : s = 1
  · simpa using shell_end u zero hj hs ht eq (Or.inr atEnd)
  have phase := shell_phase u zero hj hs ht eq
  have last : j < 2*n := by unfold top at hj; omega
  have nn : 0 ≤ (((j+1)/2 : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases shell_inner_xy (by omega) last z t with ⟨a,b⟩|⟨a,b⟩
  · have values : s = 3/5 ∧ t = 3/5 := by
      rcases phase with e|e
      · constructor <;> linarith
      exact False.elim (atEnd (by linarith))
    rw [values.2] at b y
    linarith [values.1]
  have values : s = 3/5 ∧ t = 2/5 := by
    rcases phase with e|e
    · exact False.elim (atEnd (by linarith))
    constructor <;> linarith
  rw [values.2] at b y
  linarith [values.1]

theorem shell_closing (hn : 0 < n) (u : units n z) (hj : j < top n)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (eq : arc (place n z) (2*n) false s = arc (place n z) j false t) :
    ((2*n:ℕ):ℝ) + s = (j:ℝ) + t := by
  have last : 2*n < top n := by unfold top; omega
  by_cases start : j = 0
  · subst j
    simpa using (shell_opening hn u last ht hs eq.symm).symm
  by_cases same : j = 2*n
  · subst j
    rw [shell_same u last eq]
  have inside : j < 2*n := by unfold top at hj; omega
  have bound : arc (place n z) j false t 0 ≤ 1 := by
    rcases shell_inner_xy (by omega) inside z t with ⟨a,_⟩|⟨a,_⟩ <;> linarith [ht.1,ht.2]
  rw [← eq,(shell_last_xy hn z s).1] at bound
  exact shell_end u last hj hs ht eq (Or.inl (by linarith [hs.1]))

assert_kernel_only shell_first_xy
assert_kernel_only shell_last_xy
assert_kernel_only shell_inner_xy
assert_kernel_only shell_opening
assert_kernel_only shell_closing

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring
