import TetraStereo.Combinatorics.UniversalHingeClosed
import TetraStereo.Combinatorics.UniversalHingePalette

/-!
# Cosine tolerance and finite junction colourings

Replace every edge by a private unit bridge. A strict solution on colour
classes can be pulled apart in any open neighbourhood, then lifted to a
drawing of the actual bonds. Four colours need arbitrarily little positive
tolerance around −1/3. Five colours suffice above 20/57. The cosines
are measured at the private atoms only.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip UniversalStereo

variable {I : Type}

def tol (δ : ℚ) (e : I × I) : Linkage I :=
  ⟨e.1,e.2,1,.closed (-1/3-δ) (-1/3+δ)⟩

namespace Tolerance

theorem span_iff (δ : ℚ) (e : I × I) (p : I → V) :
    (tol δ e).SpanFits p ↔ 0 < ‖p e.1-p e.2‖ ∧ ‖p e.1-p e.2‖ < 2 ∧
      8/3-2*(δ:ℝ) ≤ ‖p e.1-p e.2‖^2 ∧ ‖p e.1-p e.2‖^2 ≤ 8/3+2*(δ:ℝ) := by
  simp only [Linkage.SpanFits,tol,Linkage.angle,Band.closed,Band.contains,
    Bool.false_eq_true,↓reduceIte]
  push_cast
  rw [mul_one]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

def Interior (δ : ℚ) (E : List (I × I)) (p : I → V) :=
  ∀ e ∈ E, 0 < ‖p e.1-p e.2‖ ∧ ‖p e.1-p e.2‖ < 2 ∧
    8/3-2*(δ:ℝ) < ‖p e.1-p e.2‖^2 ∧ ‖p e.1-p e.2‖^2 < 8/3+2*(δ:ℝ)

theorem interior_open (δ : ℚ) (E : List (I × I)) :
    IsOpen {p : I → V | Interior δ E p} := by
  induction E with
  | nil => simp [Interior]
  | cons e E ih =>
    let d (p : I → V) := ‖p e.1-p e.2‖
    have c : Continuous d := by unfold d; fun_prop
    have head : IsOpen {p : I → V | 0 < d p ∧ d p < 2 ∧
        8/3-2*(δ:ℝ) < d p^2 ∧ d p^2 < 8/3+2*(δ:ℝ)} := by
      simp only [Set.setOf_and]
      exact (isOpen_lt continuous_const c).inter ((isOpen_lt c continuous_const).inter
        ((isOpen_lt continuous_const (c.pow 2)).inter (isOpen_lt (c.pow 2) continuous_const)))
    simpa [Interior,d,Set.setOf_and] using head.inter ih

variable [Fintype I] [DecidableEq I] {δ : ℚ} {E : List (I × I)}

theorem strict_drawing {p : I → V} (fit : Interior δ E p)
    {U : Set (I → V)} (ho : IsOpen U) (m : p ∈ U) :
    ∃ q ∈ U, Linkage.Drawing (E.map (tol δ)) q := by
  obtain ⟨q,⟨mem,h⟩,inj,_⟩ := generic_open (ho.inter (interior_open δ E)) (p:=p) ⟨m,fit⟩
  refine ⟨q,mem,(Linkage.drawing_iff _ q).mpr ⟨inj,?_⟩⟩
  intro f hf
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
  obtain ⟨a,b,c,d⟩ := h e he
  exact (span_iff δ e q).mpr ⟨a,b,c.le,d.le⟩

theorem four (c : I → Fin 4) (proper : ∀ e ∈ E, c e.1 ≠ c e.2) (positive : 0 < δ) :
    ∃ p, Linkage.Drawing (E.map (tol δ)) p := by
  let t := Real.sqrt (8/3)
  have ht : 0 < t := by unfold t; positivity
  have sq : t^2 = 8/3 := Real.sq_sqrt (by norm_num)
  have small : t < 2 := by nlinarith
  let p := fun i => Palette.long t (c i).succ
  have fit : Interior δ E p := by
    intro e m
    have ne := proper e m
    have diff : (c e.1).succ ≠ (c e.2).succ := (Fin.succ_injective _).ne ne
    have notPoles : ¬ Palette.poles (c e.1).succ (c e.2).succ := by
      simp only [Palette.poles,Fin.val_succ]
      omega
    have eq : ‖p e.1-p e.2‖ = t := Palette.long_eq ht diff notPoles
    rw [eq,sq]
    have d : (0:ℝ) < δ := by exact_mod_cast positive
    exact ⟨ht,small,by linarith,by linarith⟩
  simpa using strict_drawing fit isOpen_univ (Set.mem_univ _)

theorem five (c : I → Fin 5) (proper : ∀ e ∈ E, c e.1 ≠ c e.2) (wide : 20/57 < δ) :
    ∃ p, Linkage.Drawing (E.map (tol δ)) p := by
  have fit : Interior δ E (Five.junctions ∘ c) := by
    intro e m
    have d : ((20/57:ℚ):ℝ) < (δ:ℝ) := Rat.cast_lt.mpr wide
    push_cast at d
    obtain ⟨a,b⟩ := Five.junctions_range _ _ (proper e m)
    obtain ⟨l,r⟩ := Five.junctions_dist _ _ (proper e m)
    simp only [Function.comp_apply]
    exact ⟨zero_lt_one.trans l,r,by linarith,by linarith⟩
  simpa using strict_drawing fit isOpen_univ (Set.mem_univ _)

assert_kernel_only span_iff
assert_kernel_only interior_open
assert_kernel_only strict_drawing
assert_kernel_only four
assert_kernel_only five
end Tolerance
end TetraStereo.Combinatorics.Universal.Hinge
