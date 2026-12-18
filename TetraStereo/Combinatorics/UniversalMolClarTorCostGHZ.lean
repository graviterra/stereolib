import TetraStereo.Combinatorics.UniversalMolClarTorCostRival
import TetraStereo.Combinatorics.UniversalMolClarRealOrder

/-! # Sharp axis threshold, including competitors of arbitrary rank

Opposite GHZ phases witness the lower bound with *real pure*
targets. The same off-axis threshold suffices for real pure targets
using only X and Z, against unrestricted physical competitors.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

variable {h t i n : ℕ}

theorem gap_site {w : Quantum.Word (Fin h)} (l : totalFlips w < 2*h) :
    ∃ j, w j = one ∨ w j = Z := by
  by_contra! m
  have e (j) : flips (w j) = 2 := by
    have p := m j
    cases q : w j <;> simp_all [flips]
  simp [totalFlips,e,mul_comm] at l

theorem ghz_blind {w : Quantum.Word (Fin h)} (l : totalFlips w < 2*h) :
    read (vector (ghz 1)) (matrix w) = read (vector (ghz (-1))) (matrix w) := by
  obtain ⟨j,p⟩ := gap_site l
  have z (b : Bool) : matrix w (fun _ => b) (fun _ => !b) = 0 := by
    apply prod_eq_zero (mem_univ j)
    rcases p with e|e <;> cases b <;> simp [pauli,entry,e]
  simp [read_vector,ghz_form,show matrix w (fun _ => false) (fun _ => true) = 0 from z false,
    show matrix w (fun _ => true) (fun _ => false) = 0 from z true]

theorem ghz_signal :
    read (vector (ghz (J := Fin h) 1)) (matrix (fun _ => X)) -
      read (vector (ghz (J := Fin h) (-1))) (matrix (fun _ => X)) = 4 := by
  simp [read_vector,ghz_form,matrix,tens,pauli,entry]
  ring

theorem strict_real_target {v : Label h → ℂ} {B : Ens (Torus.State h) n}
    (ht : 2*h ≤ t) (p : RealVec v) (d : XData t (Torus.prepare (vector v)) B) :
    gram (Torus.prepare (vector v)) = gram B := by
  have e := confines (by omega) (x_iff.mp d)
  have q : XData t (Torus.prepare (vector v)) (Torus.prepare (Torus.recover B)) := e.symm ▸ d
  have m := real_unique (B := Torus.recover B) p (fun w g =>
    axis_iff.mp (x_iff.mp q) w (yes.mpr g) ((total_flips_le w).trans ht))
  exact (prepare_faithful.mpr m).trans (congrArg gram e)

theorem axis_lower (l : t < 2*h) :
    ∃ v w : Label h → ℂ, RealVec v ∧ RealVec w ∧
      read (vector v) eye = 1 ∧ read (vector w) eye = 1 ∧
      gram (Torus.prepare (vector v)) ≠ gram (Torus.prepare (vector w)) ∧
      AxisData false t (Torus.prepare (vector v)) (Torus.prepare (vector w)) := by
  have e := ghz_blind (w := fun _ : Fin h => one) (by simp [totalFlips,flips];omega)
  rw [matrix_one] at e
  obtain ⟨c,p,a,b,d⟩ := normalize_two _ _ e ghz_diff
  refine ⟨fun x => c * ghz 1 x,fun x => c * ghz (-1) x,?_,?_,a,b,
    mt prepare_faithful.mp d,axis_iff.mpr ?_⟩
  · intro x
    rw [map_mul,p,ghz_real 1 (by simp) x]
  · intro x
    rw [map_mul,p,ghz_real (-1) (by simp) x]
  · intro w _ f
    apply read_eq.mp
    change read (scale c (vector (ghz 1))) (matrix w) = read (scale c (vector (ghz (-1)))) (matrix w)
    rw [read_scale,read_scale,ghz_blind (f.trans_lt l)]

theorem pauli_iff :
    (∀ (i n) (A : Ens (Label h) i) (B : Ens (Torus.State h) n),
      read (Torus.prepare A) eye = 1 → read B eye = 1 →
      Settings false t (Torus.prepare A) B → gram (Torus.prepare A) = gram B) ↔ 2*h ≤ t := by
  refine ⟨fun u => le_of_not_gt fun l => ?_,fun ht _ _ _ _ _ _ d => strict_pauli ht (settings_iff.mp d)⟩
  obtain ⟨v,w,_,_,a,b,n,d⟩ := axis_lower l
  apply n
  apply u _ _ _ _ _ _ (settings_iff.mpr d)
  · rwa [read_energy,prepare_energy,← read_energy]
  · rwa [read_energy,prepare_energy,← read_energy]

theorem target_iff :
    (∀ (v : Label h → ℂ) (n) (B : Ens (Torus.State h) n), RealVec v →
      read (vector v) eye = 1 → read B eye = 1 →
      Settings true t (Torus.prepare (vector v)) B → gram (Torus.prepare (vector v)) = gram B)
    ↔ 2*h ≤ t := by
  refine ⟨fun u => le_of_not_gt fun l => ?_,
    fun ht _ _ _ p _ _ d => strict_real_target ht p (x_iff.mpr (settings_iff.mp d))⟩
  obtain ⟨v,w,p,_,a,b,n,d⟩ := axis_lower l
  apply n
  apply u _ _ _ p a _ (settings_iff.mpr (fun x _ f => d x (any x) f))
  rwa [read_energy,prepare_energy,← read_energy]

assert_kernel_only axis_lower
assert_kernel_only pauli_iff
assert_kernel_only target_iff
end
end TetraStereo.Clar.TorCost
