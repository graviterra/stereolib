import TetraStereo.Combinatorics.UniversalGuardSquare

/-!
# Closing the two missing vertices of a cube

Each uses one quadratic. A positive discriminant at the reference
cube permits the same continuous choice in a neighborhood.
-/
noncomputable section
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge
open Site HexagonStrip
open scoped InnerProductSpace

def disc (m y q : ℝ) := (1+2*y^2)*(1-q^2/2) - (2-m*q)^2/2
def liftH (m y q : ℝ) := (Real.sqrt (disc m y q) - y*(2-m*q))/(1+2*y^2)
def liftK (m y q : ℝ) := 2-m*q+2*y*liftH m y q

structure Cap (m y q h k : ℝ) : Prop where
  edge : q^2/2+h^2+k^2/2 = 1
  rim : 2*y*h-k = m*q-2

theorem cap {m y q : ℝ} (e : 0 ≤ disc m y q) :
    Cap m y q (liftH m y q) (liftK m y q) := by
  have d : 0 < 1+2*y^2 := by positivity
  constructor
  · have f : liftH m y q * (1+2*y^2) + y*(2-m*q) = Real.sqrt (disc m y q) := by
      rw [liftH,div_mul_cancel₀ _ d.ne',sub_add_cancel]
    have g := congrArg (fun x : ℝ => x^2) f
    dsimp only at g
    rw [Real.sq_sqrt e,disc] at g
    apply mul_left_cancel₀ d.ne'
    unfold liftK
    linear_combination g
  · unfold liftK; ring

def build (m c s q : ℝ) :=
  layout m c s q (liftH m (c-s) q) (liftK m (c-s) q)
    (liftH m (c-s) m) (liftK m (c-s) m)

structure Data (m c s q r t : ℝ) : Prop where
  circle : c^2+2*s^2=1
  axis : m=c+2*s
  span : 2*m^2 = 1+r^2+2*t*r
  projection : m*q=1+t*r
  first : 0 ≤ disc m (c-s) q
  second : 0 ≤ disc m (c-s) m

variable {m c s q r t : ℝ}

theorem Data.energy (g : Data m c s q r t) : m^2/2 + (c-s)^2 = 3/2 := by
  rw [g.axis]
  linarith only [g.circle]

theorem Data.cage (g : Data m c s q r t) :
    let p := build m c s q
    Skeleton p r t ∧ ‖p B-p A‖^2 = 1 ∧ ‖p C-p D‖^2 = 1 ∧
      ‖p U-p D‖^2 = 1 ∧ ‖p V'-p D‖^2 = 1 := by
  obtain ⟨u,v,_⟩ := junctions m c s q (liftH m (c-s) q) (liftK m (c-s) q)
    (liftH m (c-s) m) (liftK m (c-s) m) g.circle g.axis
  have a := cap g.first
  have b := cap g.second
  refine ⟨⟨u,v,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> dsimp only [build,layout]
  · rw [dist2]; linarith only [a.edge]
  · rw [dist2]; linarith only [a.edge,g.span,g.projection]
  · rw [dot]; linarith only [a.edge,g.projection]
  · rw [dist2]; linarith only [a.edge,a.rim,g.energy]
  · rw [dist2]; linarith only [b.edge,b.rim,g.energy]
  · rw [dist2]; linarith only [b.edge]
  rw [dist2]; linarith only [b.edge]

theorem Data.safe (g : Data m c s q r t)
    (inj : Function.Injective (build m c s q)) (small : 2*s^2 < 1/50)
    (ne : r^2+2*t*r ≠ 1) : Full (build m c s q) r t := by
  have h := g.cage
  have e := (junctions m c s q (liftH m (c-s) q) (liftK m (c-s) q)
    (liftH m (c-s) m) (liftK m (c-s) m) g.circle g.axis).2.2
  obtain ⟨l,b⟩ := hands m c s q (liftH m (c-s) q) (liftK m (c-s) q)
    (liftH m (c-s) m) (liftK m (c-s) m) g.circle g.axis
  have ns : s ≠ 0 := by
    intro z
    apply ne
    have a : m = c := by linarith [g.axis]
    have w := g.span
    rw [a] at w
    nlinarith [g.circle]
  refine ⟨inj,h.1,?_,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,?_,?_⟩
  · unfold SquareTest build
    rw [e]
    exact ⟨by positivity,small⟩
  · unfold build; rw [l]; norm_num
  unfold build; rw [b]; norm_num

assert_kernel_only cap
assert_kernel_only Data.cage
assert_kernel_only Data.safe
end TetraStereo.Combinatorics.Universal.Guard.Bridge
