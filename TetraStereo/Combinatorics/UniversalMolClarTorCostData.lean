import TetraStereo.Combinatorics.UniversalMolClarTorCostBivariate
import TetraStereo.Combinatorics.UniversalMolClarLoopMarginals

/-! # Axis and marginal data

For an axis budget, all Z factors are free. For a marginal budget,
the retained set counts all individual physical spins.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

variable {h i n t : ℕ} {r : Bool}

def AxisData (r : Bool) (t : ℕ) (A : Ens (Torus.State h) i) (B : Ens (Torus.State h) n) :=
  ∀ w : Pattern h, permitted r w → other Z w ≤ t → read A (matrix w) = read B (matrix w)

def XData (t : ℕ) (A : Ens (Torus.State h) i) (B : Ens (Torus.State h) n) :=
  ∀ w : Pattern h, RealWord w → occurs X w ≤ t → read A (matrix w) = read B (matrix w)

def RealProducts (A : Ens (Torus.State h) i) (B : Ens (Torus.State h) n) :=
  ∀ M : Sites (Idx h) → Obs Bool, (∀ j, Sym (M j)) → read A (tens M) = read B (tens M)

theorem real_flips {J : Type*} [Fintype J] {w : Quantum.Word J} (p : RealWord w) :
    other Z w = occurs X w := by
  have e : occurs Y w = 0 := by unfold RealWord at p; simp [occurs,p]
  have := split_weight (a := Z) (by decide) w
  have := partition_weight w
  omega

theorem yes {J : Type*} {w : Quantum.Word J} : permitted true w ↔ RealWord w :=
  ⟨fun p => p rfl,fun p _ => p⟩

theorem any {J : Type*} (w : Quantum.Word J) : permitted false w := by simp [permitted]

theorem read_eq {J : Type*} [Fintype J] [DecidableEq J] {A : Ens (Spin J) i}
    {B : Ens (Spin J) n} {w : Quantum.Word J} :
    read A (matrix w) = read B (matrix w) ↔ table A w = table B w := by
  rw [← moments,← moments,Complex.ofReal_inj]

theorem x_iff {A : Ens (Torus.State h) i} {B : Ens (Torus.State h) n} :
    XData t A B ↔ AxisData true t A B := by
  constructor
  · exact fun e w g f => e w (yes.mp g) ((real_flips (yes.mp g)).symm.trans_le f)
  · exact fun e w g f => e w (yes.mpr g) ((real_flips g).trans_le f)

theorem products_iff {A : Ens (Torus.State h) i} {B : Ens (Torus.State h) n} :
    RealProducts A B ↔ AxisData true (50*h) A B := by
  constructor
  · intro e w p _
    apply e
    intro j
    have v := p rfl j
    cases a : w j <;> simp_all [Quantum.Sym,pauli,entry]
  · intro e
    exact sym_eq (fun w p => read_eq.mp (e _ (yes.mpr p) (all_flips w)))

variable {A : Ens (Label h) i} {B : Ens (Label h) n}

theorem axis_iff :
    AxisData r t (Torus.prepare A) (Torus.prepare B) ↔
      ∀ w, permitted r w → totalFlips w ≤ t → table A w = table B w := by
  constructor
  · intro e w p f
    exact read_eq.mp (recover (s := 50*h) (fun w g _ a => e w g a)
      w p ((total_spins_le w).trans (by omega)) f)
  · intro e w g f
    exact simulate (s := 50*h) (fun w p _ a => read_eq.mpr (e w p a)) w g (all_spins w) f

theorem marginal_iff :
    UpTo t (Torus.prepare A) (Torus.prepare B) ↔
      ∀ w, totalSpins w ≤ t → table A w = table B w := by
  rw [up_to_iff]
  constructor
  · intro e w s
    exact read_eq.mp (recover (r := false) (f := 50*h) (fun w _ a _ => e w a)
      w (any w) s ((total_flips_le w).trans (by omega)))
  · intro e w s
    exact simulate (f := 50*h) (fun w _ a _ => read_eq.mpr (e w a)) w (any w) s (all_flips w)

theorem pauli_upper (ht : 2*h ≤ t)
    (d : AxisData false t (Torus.prepare A) (Torus.prepare B)) : gram A = gram B :=
  tomography.mp (funext fun w => axis_iff.mp d w (any w) ((total_flips_le w).trans ht))

theorem real_upper (ht : 2*h ≤ t)
    (d : XData t (Torus.prepare A) (Torus.prepare B)) : RealProducts (Torus.prepare A) (Torus.prepare B) :=
  products_iff.mpr (axis_iff.mpr fun w g _ =>
    axis_iff.mp (x_iff.mp d) w g ((total_flips_le w).trans ht))

theorem marginal_upper (ht : 4*h ≤ t)
    (d : UpTo t (Torus.prepare A) (Torus.prepare B)) : gram A = gram B :=
  tomography.mp (funext fun w => marginal_iff.mp d w ((total_spins_le w).trans ht))

assert_kernel_only axis_iff
assert_kernel_only marginal_iff
assert_kernel_only pauli_upper
assert_kernel_only real_upper
assert_kernel_only marginal_upper
end
end TetraStereo.Clar.TorCost
