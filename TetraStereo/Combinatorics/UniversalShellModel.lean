import TetraStereo.Combinatorics.HexagonCageShell

/-!
# Full tetrahedral shells without a cover hypothesis

At each carbon, choose four unit vectors with the tetrahedral scalar
products. A ray has hydrogen exactly when no carbon is present one
carbon bond away. This keeps the orientational freedom of isolated
carbons and terminal carbons. Every original completion is represented,
including its actual hydrogen points, without a uniqueness requirement.
-/

namespace TetraStereo.Combinatorics.UniversalShell

open HexagonCage HexagonHydrogen HexagonStrip
open scoped InnerProductSpace

abbrev Rays (I : Type) := I → Fin 4 → V

variable {I : Type}

def Vacant (p : I → V) (r : Rays I) (i : I) (k : Fin 4) : Prop :=
  ∀ j, p j ≠ p i + r i k

def caps (p : I → V) (r : Rays I) (u z : V) : Prop :=
  ∃ i k, Vacant p r i k ∧ p i = u ∧ tip (p i) (r i k) = z

/-- All comparisons here use the same units as the completion model.
No assumption on graph degree enters the choice of four rays. -/
structure Valid (G : I → I → Prop) (p : I → V) (r : Rays I) : Prop where
  unit : ∀ i k, ‖r i k‖^2 = 1
  tetra : ∀ i k l, k ≠ l → ⟪r i k,r i l⟫_ℝ = -1/3
  carbon : ∀ i j, ‖p j - p i‖^2 = 1 → ∃ k, p j - p i = r i k
  cc : ∀ i j, i ≠ j → ¬ G i j → 23716 < gap (p i) (p j)
  ch : ∀ i k, Vacant p r i k → ∀ j, i ≠ j → 30361 < gap (tip (p i) (r i k)) (p j)
  hh : ∀ i k, Vacant p r i k → ∀ j l, Vacant p r j l → i ≠ j →
    33856 < gap (tip (p i) (r i k)) (tip (p j) (r j l))

variable {G : I → I → Prop} {p : I → V} {hands : List (Hand I)}
  {r : Rays I} {H : V → V → Prop}

theorem caps_iff (inj : Function.Injective p) (i : I) (x : V) :
    caps p r (p i) x ↔ ∃ k, Vacant p r i k ∧ tip (p i) (r i k) = x := by
  constructor
  · rintro ⟨j,k,hv,e,hx⟩
    obtain rfl := inj e
    exact ⟨k,hv,hx⟩
  · rintro ⟨k,hv,hx⟩
    exact ⟨i,k,hv,rfl,hx⟩

theorem Valid.occupied (v : Valid G p r) (inj : Function.Injective p) :
    OccupiedShells (Set.range p) (caps p r) := by
  rintro _ ⟨i,rfl⟩
  refine ⟨r i,v.unit i,v.tetra i,?_,?_,?_⟩
  · intro k
    by_cases h : Vacant p r i k
    · exact .inr ⟨i,k,h,rfl,rfl⟩
    left
    unfold Vacant at h
    push Not at h
    exact h
  · rintro _ ⟨j,rfl⟩ hj
    exact v.carbon i j hj
  · intro x hx
    obtain ⟨k,_,he⟩ := (caps_iff inj i x).mp hx
    exact ⟨k,he.symm⟩

theorem Valid.completion (v : Valid G p r) (inj : Function.Injective p) :
    Completion G p (caps p r) := by
  refine ⟨?_,v.occupied inj,v.cc,?_,?_⟩
  · rintro u x ⟨i,_,_,he,_⟩
    exact ⟨i,he⟩
  · intro i x hx
    obtain ⟨k,hk,rfl⟩ := (caps_iff inj i x).mp hx
    exact v.ch i k hk
  · intro i x hx j y hy
    obtain ⟨k,hk,rfl⟩ := (caps_iff inj i x).mp hx
    obtain ⟨l,hl,rfl⟩ := (caps_iff inj j y).mp hy
    exact v.hh i k hk j l hl

private theorem vacant_of_tip (h : Completion G p H) (i : I) (k : Fin 4)
    (hr : ‖r i k‖^2 = 1) (hx : H (p i) (tip (p i) (r i k))) :
    Vacant p r i k := by
  intro j hj
  have hij : i ≠ j := by
    rintro rfl
    have hz : r i k = 0 := add_left_cancel (hj.symm.trans (add_zero (p i)).symm)
    rw [hz,norm_zero] at hr
    norm_num at hr
  have hc := h.ch i _ hx j hij
  rw [hj,gap,tip,show (154:ℝ) • ((p i + (109/154:ℝ) • r i k) - (p i + r i k)) =
    (-45:ℝ) • r i k by module,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hr] at hc
  norm_num at hc

/-- The pointwise hydrogen relation is preserved, including its parent
index. This direction does not need injectivity of carbon positions. -/
theorem rays_of_completion (h : Completion G p H) :
    ∃ r, Valid G p r ∧ H = caps p r := by
  let r := fun i => Classical.choose (h.shells (p i) ⟨i,rfl⟩)
  have hs := fun i => Classical.choose_spec (h.shells (p i) ⟨i,rfl⟩)
  have tip_of_vacant (i k) (hv : Vacant p r i k) : H (p i) (tip (p i) (r i k)) := by
    rcases (hs i).2.2.1 k with ⟨j,hj⟩|hx
    · exact (hv j hj).elim
    exact hx
  refine ⟨r,⟨fun i => (hs i).1,fun i => (hs i).2.1,?_,h.cc,?_,?_⟩,?_⟩
  · intro i j hj
    exact (hs i).2.2.2.1 _ ⟨j,rfl⟩ hj
  · intro i k hk
    exact h.ch _ _ (tip_of_vacant i k hk)
  · intro i k hk j l hl
    exact h.hh _ _ (tip_of_vacant i k hk) _ _ (tip_of_vacant j l hl)
  · funext u z
    apply propext
    constructor
    · intro hz
      obtain ⟨i,rfl⟩ := h.parents hz
      obtain ⟨k,hk⟩ := (hs i).2.2.2.2 z hz
      change z = tip (p i) (r i k) at hk
      rw [hk] at hz
      exact ⟨i,k,vacant_of_tip h i k ((hs i).1 k) hz,rfl,hk.symm⟩
    · rintro ⟨i,k,hk,rfl,rfl⟩
      exact tip_of_vacant i k hk

theorem completion_exact (inj : Function.Injective p) :
    Completion G p H ↔ ∃ r, Valid G p r ∧ H = caps p r := by
  refine ⟨rays_of_completion,?_⟩
  rintro ⟨r,v,rfl⟩
  exact v.completion inj

theorem completion_iff (m : Model G hands p) :
    (∃ H, Completion G p H) ↔ ∃ r, Valid G p r := by
  constructor
  · rintro ⟨H,h⟩
    obtain ⟨r,v,_⟩ := rays_of_completion h
    exact ⟨r,v⟩
  · rintro ⟨r,v⟩
    exact ⟨_,v.completion m.inj⟩

assert_kernel_only caps_iff
assert_kernel_only Valid.occupied
assert_kernel_only Valid.completion
assert_kernel_only rays_of_completion
assert_kernel_only completion_exact
assert_kernel_only completion_iff

end TetraStereo.Combinatorics.UniversalShell
