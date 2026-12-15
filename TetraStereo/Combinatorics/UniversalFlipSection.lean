import TetraStereo.Combinatorics.UniversalFlipRadius
import TetraStereo.Combinatorics.UniversalFlipCompass

/-!
# A continuous planar realization for every admissible length vector

The origin is vertex zero. Choose the first ray, then always take
the nonnegative turn of the radius. The shorter perimeter arc fixes
the radial coordinate. The triangles may become flat and the resulting
polygon may overlap itself. Only the cyclic lengths are constrained.
-/
namespace TetraStereo.Combinatorics.Universal.Flip.Cone
open HexagonStrip
noncomputable section

abbrev Sides (n : ℕ) := {l : Fin (n+3) → ℝ // Admissible l}
variable {n : ℕ}

def rays (l : Sides n) : ℕ → V
  | 0 => l.val 0 • !₂[1,0,0]
  | k+1 => advance (rays l k) (radius l.val (k+1)) (radius l.val (k+2))
      (if h : k+1 < n+3 then l.val ⟨k+1,h⟩ else 0)

private theorem step (l : Sides n) (k : ℕ) (hk : k ≤ n)
    (flat : rays l k 2 = 0) (len : ‖rays l k‖ = radius l.val (k+1)) :
    rays l (k+1) 2 = 0 ∧ ‖rays l (k+1)‖ = radius l.val (k+2) ∧
    ‖rays l k - rays l (k+1)‖ = l.val ⟨k+1,by omega⟩ := by
  have tri := radius_triangle l.property (k := k+1) (by omega) (by omega)
  rw [rays,dif_pos (by omega : k+1 < n+3)]
  exact advance_spec flat len (radius_pos l.property (by omega) (by omega))
    (radius_pos l.property (by omega) (by omega)) (l.property _).1 tri.1 tri.2.1 tri.2.2

theorem rays_spec (l : Sides n) (k : ℕ) (hk : k ≤ n+1) :
    rays l k 2 = 0 ∧ ‖rays l k‖ = radius l.val (k+1) := by
  induction k with
  | zero =>
    have unit : ‖(!₂[1,0,0] : V)‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
      norm_num [Fin.sum_univ_succ]
    rw [rays,norm_smul,unit,Real.norm_eq_abs,abs_of_pos (l.property 0).1,
      radius_one l.property,mul_one]
    simp
  | succ k ih =>
    obtain ⟨f,d⟩ := ih (by omega)
    obtain ⟨a,b,_⟩ := step l k (by omega) f d
    exact ⟨a,b⟩

theorem rays_cont (n k : ℕ) (hk : k ≤ n+1) : Continuous (fun l : Sides n => rays l k) := by
  induction k with
  | zero =>
    simp only [rays]
    exact ((continuous_apply (0 : Fin (n+3))).comp (continuous_subtype_val (p := Admissible))).smul continuous_const
  | succ k ih =>
    simp only [rays,dif_pos (by omega : k+1 < n+3)]
    exact advance_cont (ih (by omega)) ((radius_cont n _).comp continuous_subtype_val)
      ((radius_cont n _).comp continuous_subtype_val) ((continuous_apply _).comp continuous_subtype_val)
      (fun l => radius_pos l.property (by omega) (by omega))

def layout (l : Sides n) (i : Fin (n+3)) : V :=
  if i.val = 0 then 0 else rays l (i.val-1)

theorem layout_cont (n : ℕ) : Continuous (layout (n := n)) := by
  apply continuous_pi
  intro i
  by_cases eq : i.val = 0
  · simp [layout,eq,continuous_const]
  simpa [layout,eq] using rays_cont n (i.val-1) (by omega)

theorem layout_sides (l : Sides n) (i : Fin (n+3)) :
    ‖layout l i - layout l (i+1)‖ = l.val i := by
  by_cases first : i.val = 0
  · have a := (rays_spec l 0 (by omega)).2
    rw [radius_one l.property] at a
    have e : i = 0 := Fin.ext first
    subst i
    simpa [layout] using a
  by_cases last : i.val = n+2
  · have e : i = Fin.last (n+2) := Fin.ext last
    have eq : (i+1).val = 0 := by
      rw [Fin.val_add_eq_ite,Fin.val_one]
      split <;> omega
    rw [layout,layout,if_neg first,if_pos eq,sub_zero,last,show n+2-1 = n+1 by omega,
      (rays_spec _ _ (by omega)).2,radius_last l.property,e]
  have eq : (i+1).val = i.val+1 := by
    rw [Fin.val_add_eq_ite,Fin.val_one]
    split <;> omega
  obtain ⟨a,b⟩ := rays_spec l (i.val-1) (by omega)
  have h := (step l (i.val-1) (by omega) a b).2.2
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ i.val)] at h
  simpa [layout,first,eq] using h

assert_kernel_only rays_spec
assert_kernel_only layout_cont
assert_kernel_only layout_sides

end
end TetraStereo.Combinatorics.Universal.Flip.Cone
