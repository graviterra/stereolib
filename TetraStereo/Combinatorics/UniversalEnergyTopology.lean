import TetraStereo.Combinatorics.UniversalEnergy
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LocalExtr

/-!
# Trapped minima and robustness against energy error

A low point enclosed by a higher surface suffices. It need not be
stationary. Only the centre and the surface require a comparison of
the two energy functions. Compactness is needed for attainment, not
for the inequality on every continuous escape route.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open Set Filter Topology

variable {α : Type}

theorem continuous_eval (e : Expr α) : Continuous (fun x => e.eval x) := by
  induction e with
  | var i => exact continuous_apply i
  | rat => exact continuous_const
  | add a b ha hb => exact ha.add hb
  | sub a b ha hb => exact ha.sub hb
  | mul a b ha hb => exact ha.mul hb

theorem continuous_delta (fs : List (Expr α)) (x : α → ℝ) : Continuous (delta fs x) := by
  induction fs with
  | nil => exact continuous_const
  | cons e es ih =>
    simp only [show delta (e::es) x = fun y => (e.eval x - e.eval y)^2 + delta es x y
      from funext (delta_cons e es x)]
    exact ((continuous_const.sub (continuous_eval e)).pow 2).add ih

theorem term_le_delta (fs : List (Expr α)) (x y : α → ℝ) (e : Expr α) (he : e ∈ fs) :
    (e.eval x - e.eval y)^2 ≤ delta fs x y := by
  induction fs with
  | nil => contradiction
  | cons a fs ih =>
    rw [delta_cons]
    rcases List.mem_cons.mp he with rfl|h
    · exact le_add_of_nonneg_right (delta_nonneg ..)
    exact (ih h).trans (le_add_of_nonneg_left (sq_nonneg _))

variable {X : Type} {A T : X → Prop} {E F : X → ℝ} {x : X} {r b ε : ℝ}

/-- d is a scalar progress coordinate, normally the squared deviation
of a feature vector from its value at x. -/
structure Wall (A T : X → Prop) (E d : X → ℝ) (x : X) (r b : ℝ) : Prop where
  allowed : A x
  inside : d x < r
  safe : ∀ y, A y → d y < r → T y
  rim : ∀ y, A y → d y = r → E x + b < E y

variable {d : X → ℝ}

theorem Wall.transfer (h : Wall A T E d x r b)
    (low : F x ≤ E x + ε)
    (high : ∀ y, A y → d y = r → E y ≤ F y + ε) :
    Wall A T F d x r (b - 2*ε) := by
  refine ⟨h.allowed,h.inside,h.safe,?_⟩
  intro y hy hd
  linarith only [low,high y hy hd,h.rim y hy hd]

theorem Found.wall {s : System α} {b : ℚ} (h : Found s (.wall b)) :
    ∃ x r, Wall (fun y => s.domain.Holds y) (fun y => s.target.Holds y)
      (fun y => s.energy.eval y) (delta s.features x) x r b := by
  obtain ⟨x,r,hr,hx,_,hy⟩ := h
  exact ⟨x,r,hx,by simpa using hr,
    fun y a => (hy y a).1,fun y a => (hy y a).2⟩

variable [TopologicalSpace X]

/-- Every connected set reaching a failed request contains a state
above the threshold. In particular this applies to a path image. -/
theorem Wall.escape (h : Wall A T E d x r b) {K : Set X} (hc : IsPreconnected K)
    (ha : ∀ y ∈ K, A y) (hd : ContinuousOn d K) (hx : x ∈ K)
    {z : X} (hz : z ∈ K) (ht : ¬ T z) :
    ∃ y ∈ K, d y = r ∧ E x + b < E y := by
  have hge : r ≤ d z := not_lt.mp (fun e => ht (h.safe z (ha _ hz) e))
  obtain ⟨y,hy,he⟩ := hc.intermediate_value hx hz hd (show r ∈ Icc (d x) (d z)
    from ⟨h.inside.le,hge⟩)
  exact ⟨y,hy,he,h.rim _ (ha _ hy) he⟩

/-- For compact closed basins, a minimum exists on the inside.
The same rise is certified from the *minimum*, even when the original
point was only an approximate placement. -/
theorem Wall.trapped (h : Wall A T E d x r b) (hb : 0 ≤ b) (hd : Continuous d)
    (hc : IsCompact {y | A y ∧ d y ≤ r})
    (he : ContinuousOn E {y | A y ∧ d y ≤ r}) :
    ∃ z, T z ∧ E z ≤ E x ∧ IsLocalMinOn E {y | A y} z ∧ Wall A T E d z r b := by
  have hx : x ∈ {y | A y ∧ d y ≤ r} := ⟨h.allowed,h.inside.le⟩
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn ⟨x,hx⟩ he
  have hle : E z ≤ E x := hmin hx
  have hz' : d z < r := lt_of_le_of_ne hz.2 (fun eq => by
    have ht := h.rim z hz.1 eq
    linarith)
  refine ⟨z,h.safe z hz.1 hz',hle,?_,hz.1,hz',h.safe,?_⟩
  · have hn := (isOpen_lt hd (continuous_const (y:=r))).mem_nhds hz'
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn,self_mem_nhdsWithin] with y hy ha
    exact hmin (show y ∈ {y | A y ∧ d y ≤ r} from ⟨ha,le_of_lt hy⟩)
  intro y ha hy
  exact lt_of_le_of_lt (add_le_add_left hle _) (h.rim _ ha hy)

assert_kernel_only continuous_delta
assert_kernel_only term_le_delta
assert_kernel_only Wall.transfer
assert_kernel_only Wall.escape
assert_kernel_only Wall.trapped
end TetraStereo.Combinatorics.Universal.Energy
