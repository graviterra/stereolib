import TetraStereo.Combinatorics.UniversalHingeMeter
import Mathlib.Topology.Instances.Rat

/-!
# Complete rational certificates for the reduced problem

The original lengths may force irrational interior atoms. Only the
junction coordinates have to be presented, and the checker can validate
them using exact rational arithmetic, without solving an existence query.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip UniversalStereo
variable {I : Type}

theorem rational_open {U : Set (I → V)} (o : IsOpen U) {p : I → V} (m : p ∈ U) :
    ∃ q : UniversalStereo.Coord I → ℚ, decode (fun i => (q i : ℝ)) ∈ U := by
  have c : Continuous (decode (I:=I)) := by
    apply continuous_pi
    intro i
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi
      (fun j => continuous_apply (A:=fun _ : UniversalStereo.Coord I => ℝ) (i,j)))
  have dense : DenseRange (fun q : UniversalStereo.Coord I → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (X:=fun _ => ℚ) (Y:=fun _ => ℝ)
      (f:=fun _ => ((↑) : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  exact dense.exists_mem_open (o.preimage c)
    ⟨encode p,by simpa only [Set.mem_preimage,decode_encode]⟩

theorem injective_open [Finite I] : IsOpen {p : I → V | Function.Injective p} := by
  have e : {p : I → V | Function.Injective p} =
      ⋂ i : I, ⋂ j : I, ⋂ _ : i ≠ j, {p : I → V | p i ≠ p j} := by
    ext p
    simp only [Set.mem_iInter,Set.mem_setOf_eq]
    exact ⟨fun f i j n => f.ne n,fun f i j h => by_contra fun n => f i j n h⟩
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)

variable [DecidableEq I] [Fintype I] (atoms : List I) (E : List (Piece I)) (cs : List (Constraint I))

theorem rational_iff (full : ∀ i, i ∈ atoms) (h : Indirect E) (o : IsOpen (passes cs)) :
    (∃ q, (witnessM atoms E cs q).out = true) ↔ ∃ p ∈ passes cs, Built E p := by
  constructor
  · rintro ⟨q,z⟩
    obtain ⟨_,f,m⟩ := (witnessM_iff atoms E cs full h q).mp z
    exact (assembly_open h o).mp ⟨_,m,f⟩
  rintro ⟨p,m,b⟩
  obtain ⟨q,v⟩ := rational_open (injective_open.inter ((feasible_open h).inter o))
    (p:=p) ⟨b.2.1,b.feasible,m⟩
  exact ⟨q,(witnessM_iff atoms E cs full h q).mpr v⟩

theorem decision_iff_rational (full : ∀ i, i ∈ atoms) (h : Indirect E) (o : IsOpen (passes cs)) :
    (decideM atoms E cs).out = true ↔ ∃ q, (witnessM atoms E cs q).out = true :=
  (decideM_iff atoms E cs full h o).trans (rational_iff atoms E cs full h o).symm

assert_kernel_only rational_open
assert_kernel_only injective_open
assert_kernel_only rational_iff
assert_kernel_only decision_iff_rational
end TetraStereo.Combinatorics.Universal.Hinge
