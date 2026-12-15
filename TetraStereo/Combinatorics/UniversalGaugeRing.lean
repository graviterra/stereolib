import TetraStereo.Combinatorics.UniversalGaugeTripodAssembly
import TetraStereo.Combinatorics.UniversalGaugeTwoFrames

/-! # A reduction on two labelled placements of one closed ring

Only one designated arm of each tripod participates in the long-range
readings. Ring vertices and methyl centers are fixed. The scaffold and
the three hydrogens on each added methyl are explicit. Other hydrogens
on the ring, nonbonded potentials and torsional barriers are outside this
statement.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ} {ρ : ℝ}

def marker (x : Site n) : Labelled n := .inr (x,some 0)

def measure (sq : Bool) (p : Labelled n → V) (x y : Site n) :=
  let d := ‖p (marker x) - p (marker y)‖
  if sq then d^2 else d

def passes (sq : Bool) (ρ ε : ℝ) (es : List (Fin n × Fin n)) (σ : Assignment (Site n)) :=
  ∀ z ∈ wires es,
    |measure sq (frameOne n ρ) z.1 z.2 - measure sq (frameTwo ρ σ) z.1 z.2| ≤ ε

theorem passes_iff {sq : Bool} {ε : ℝ} (hr : ρ ∈ Set.Ioc (0:ℝ) 1)
    (win : Window sq n ρ ε) (es : List (Fin n × Fin n)) (σ : Assignment (Site n)) :
    passes sq ρ ε es σ ↔ ∃ g, Coloring (relation es) g ∧ chosen σ = g ∘ Prod.fst := by
  rw [← copies_iff,← compare_iff hr win]
  unfold Compare
  rw [← wires_relation]
  cases sq <;>
    exact ⟨fun h x y e => h (x,y) e,fun h z e => h z.1 z.2 e⟩

/-- The same reference and moving placements work for every edge list
on n vertices. Only the observed pairs change. The cyclic-shift choices
are in one-to-one correspondence with the original graph colorings. -/
def ringEquiv {sq : Bool} {ε : ℝ} (hr : ρ ∈ Set.Ioc (0:ℝ) 1)
    (win : Window sq n ρ ε) (es : List (Fin n × Fin n)) :
    {g // Coloring (relation es) g} ≃
    {c : Site n → Color // passes sq ρ ε es (cyclic ∘ c)} := by
  have eq : (fun c : Site n → Color => passes sq ρ ε es (cyclic ∘ c)) =
      Compare (relation es) sq ρ ε := by
    funext c
    exact propext (by rw [passes_iff hr win,chosen_cyclic,compare_iff hr win,copies_iff])
  rw [eq]
  exact coloringEquiv hr win (relation es)

theorem ring_reduction (hn : 0 < n) (hr : ρ ∈ Set.Ioo (0:ℝ) 1) :
    Ribbon.Polygon (22*n) (Ribbon.spatial (Ribbon.loop (22*n))) ∧
    (Ribbon.spatial (Ribbon.loop (22*n))).length = 616*n+4 ∧
    Function.Injective (frameOne n ρ) ∧
    (∀ σ : Assignment (Site n), Function.Injective (frameTwo ρ σ)) ∧
    ∀ (es : List (Fin n × Fin n)), (wires es).length = 3*n + es.length ∧
    ∀ sq, (∃ σ, passes sq ρ (limit sq n ρ) es σ) ↔ Colorable (relation es) := by
  have p := Ribbon.polygon (show 0 < 22*n by omega)
  refine ⟨p,by rw [p.length]; omega,frameOne_injective n hr,frameTwo_injective hr,?_⟩
  intro es
  refine ⟨wires_count es,fun sq => ?_⟩
  have h : ρ ∈ Set.Ioc (0:ℝ) 1 := ⟨hr.1,hr.2.le⟩
  simp only [passes_iff h (limit_mem hn h sq)]
  exact ⟨fun ⟨_,g,hg,_⟩ => ⟨g,hg⟩,fun ⟨g,hg⟩ =>
    ⟨cyclic ∘ (g ∘ Prod.fst),g,hg,chosen_cyclic _⟩⟩

assert_kernel_only passes_iff
assert_kernel_only ringEquiv
assert_kernel_only ring_reduction
end
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
