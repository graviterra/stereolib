import TetraStereo.Combinatorics.UniversalMolClarSixSelectStrategy

/-! # Information goals and adaptive transcripts for pure fibers
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Quantum Inertia Six.Selection
open scoped Classical ComplexConjugate
noncomputable section

open Parity

def goal (b : Bool) (D E : Obs State) := if b then D = E else realData D E
def observe (D : Obs State) (L : Reading) := L D

def resolves (μ : State → ℝ) (b : Bool) (T : Plan Reading) :=
  ∀ D E, consistentWith μ D → consistentWith μ E →
    Plan.record (observe D) T = Plan.record (observe E) T → goal b D E

def free (μ : State → ℝ) (b : Bool) :=
  ∀ D E, consistentWith μ D → consistentWith μ E → goal b D E

def pureCost (μ : State → ℝ) (b : Bool) :=
  if free μ b then 0 else if b = true ∧ {D | consistentWith μ D}.Infinite then 2 else 1

def inspect (w : Detector) (z : State) : Reading := Six.probe (Product.effect (setting w z))
def collect (w : Detector) (l : List State) := Plan.fixed (l.map (inspect w))

variable {μ : State → ℝ} {D E : Obs State} {w : Detector} {z : State}

theorem event_read {I : Type*} [Fintype I] [DecidableEq I] (f : Bits I → ℂ)
    (W : Product.Row (Sites I)) :
    (Six.probe (Product.effect W) (gram (vector f)) : ℂ) =
      pair (gram (vector f)) (Product.effect W) := by
  have g (x y) : conj (gram (vector f) x y) = gram (vector f) y x := by
    simp [gram,vector,mul_comm]
  have k (x y) : conj (Product.effect W x y) = Product.effect W y x := by
    simp only [Product.effect,map_mul,starRingEnd_self_apply,mul_comm]
  have re : conj (pair (gram (vector f)) (Product.effect W)) =
      pair (gram (vector f)) (Product.effect W) := by
    simp only [Quantum.pair,map_sum,map_mul,g,k]
    rw [sum_comm]
  exact Complex.conj_eq_iff_re.mp re

theorem output_real (m : consistentWith μ D) :
    (inspect w z D : ℂ) = output w z D := by
  obtain ⟨f,_,_,rfl⟩ := m
  exact event_read f (setting w z)

theorem collect_iff (d : consistentWith μ D) (e : consistentWith μ E)
    (w : Detector) (l : List State) :
    Plan.record (observe D) (collect w l) = Plan.record (observe E) (collect w l) ↔
      ∀ z ∈ l, output w z D = output w z E := by
  rw [collect,Plan.record_iff,Plan.fixed_visited]
  constructor
  · intro h z m
    rw [←output_real d,←output_real e,Complex.ofReal_inj]
    exact h _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,m,rfl⟩))
  intro h L m
  obtain ⟨z,k,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  exact Complex.ofReal_inj.mp ((output_real d).trans ((h z k).trans (output_real e).symm))

theorem collect_length (D : Obs State) (w : Detector) (l : List State) :
    (Plan.record (observe D) (collect w l)).length = l.length := by
  rw [collect,Plan.fixed_length,List.length_map]

theorem resolves_full {Z : Set State} (h : identifies μ w Z) (l : List State)
    (s : ∀ z ∈ Z, z ∈ l) : resolves μ true (collect w l) := by
  intro D E d e p
  exact h D E d e (fun z m => (collect_iff d e w l).mp p z (s z m))

theorem resolves_real (h : reads μ w) : resolves μ false (collect w [first Idx]) := by
  intro D E d e p
  exact h D E d e ((collect_iff d e w _).mp p _ (List.mem_singleton.mpr rfl))

assert_kernel_only collect_iff
assert_kernel_only resolves_full
assert_kernel_only resolves_real
end
end TetraStereo.Clar.Patch50.Rigidity
