import TetraStereo.Combinatorics.UniversalNoiseHexReconstructCoordinates

/-!
# Complete squared-diagonal image of an ideal isolated six-cycle for q > 1

Every feasible triple produces explicit spatial coordinates, including
coincident midpoints. The conditions cover q = 3 and imply emptiness
for q > 3. The inputs describe unit edges and common two-hop squared
distance q with no torsion or other energetic constraints.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {q a b c : ℝ} {m u : Fin 3 → V}

theorem Frame.slack (h : Frame q m u) (i j : Fin 3) (ne : i ≠ j) :
    0 ≤ 2*(q+1)-d u i-d u j := by
  rw [← h.mid_sq i j ne]
  positivity

theorem Frame.angle_bound (h : Frame q m u) : q ≤ 3 := by
  have s := sq_nonneg ‖u 0 + u 1 + u 2‖
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,h.dot 0 1 (by decide),
    h.dot 0 2 (by decide),h.dot 1 2 (by decide)] at s
  have low : 6*(q-1) ≤ d u 0+d u 1+d u 2 := by
    unfold d
    linarith only [s]
  linarith only [low,h.slack 1 2 (by decide),h.slack 2 0 (by decide),h.slack 0 1 (by decide)]

theorem Frame.feasible (h : Frame q m u) (lo : 1 < q) :
    Feasible q (d u 0) (d u 1) (d u 2) := by
  refine ⟨h.angle_bound,?_⟩
  rcases h.split lo with central|e
  · exact .inl ⟨central 0,central 1,central 2⟩
  exact .inr ⟨h.positive lo 0,h.positive lo 1,h.positive lo 2,
    h.slack 1 2 (by decide),h.slack 2 0 (by decide),h.slack 0 1 (by decide),e⟩

theorem reconstruct (pos : 0 < a) (minor : (q-1)^2 < a*b)
    (hy : 0 ≤ 2*(q+1)-c-a) (hz : 0 ≤ 2*(q+1)-a-b)
    (hg : a*b*c-(q-1)^2*(a+b+c)-2*(q-1)^3=0)
    (area : let x := 2*(q+1)-b-c
            let y := 2*(q+1)-c-a
            let z := 2*(q+1)-a-b
            2*(x*y+y*z+z*x) = x^2+y^2+z^2) :
    ∃ m u, Frame q m u ∧ d u = ![a,b,c] :=
  ⟨_,_,Build.planar pos minor hy hz hg area⟩

def realize (q a b c : ℝ) :=
  ring (Build.base q a b c) (Build.U (Build.diag q a b c))

theorem Feasible.realizes (f : Feasible q a b c) (lo : 1 < q) :
    Cycle q (realize q a b c) ∧ obs (realize q a b c) = ![a,b,c] := by
  rw [realize,obs_ring,cycle_iff]
  obtain ⟨hi,t⟩ := f
  rcases t with ⟨rfl,rfl,rfl⟩ | ⟨ha,hb,hc,_,hy,hz,hg,area⟩
  · exact Build.central lo hi
  exact Build.planar ha (Build.strict_minor lo ha hb hc hg) hy hz hg area

theorem feasible_iff (lo : 1 < q) (v : Fin 3 → ℝ) :
    Feasible q (v 0) (v 1) (v 2) ↔ ∃ p, Cycle q p ∧ obs p = v := by
  constructor
  · intro f
    obtain ⟨h,e⟩ := f.realizes lo
    refine ⟨_,h,e.trans ?_⟩
    funext i
    fin_cases i <;> rfl
  rw [image_iff]
  rintro ⟨m,u,h,rfl⟩
  exact h.feasible lo

assert_kernel_only Frame.slack
assert_kernel_only Frame.angle_bound
assert_kernel_only Frame.feasible
assert_kernel_only reconstruct
assert_kernel_only Feasible.realizes
assert_kernel_only feasible_iff
end
end TetraStereo.Combinatorics.Universal.Noise.Hex
