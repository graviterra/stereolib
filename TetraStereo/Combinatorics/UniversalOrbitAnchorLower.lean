import TetraStereo.Combinatorics.UniversalOrbitAnchor

/-!
# A conditional lower bound from a sphere of out-of-plane motions

Two inputs are explicit. One is the antipodal coincidence theorem on a
sphere. The other is a continuous family of admissible placements with
antipodal points identified by a mirror match. The reduction below
proves neither the Borsuk–Ulam theorem nor existence of this family for
a particular graph. An independent triangle and nonzero height vector
suffice to certify chirality everywhere on such a family.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit
open Cell
variable {α β : Type}

open UniversalStereo HexagonStrip HexagonCage Mirror Set
namespace Anchor
variable {I : Type} {k r : ℕ}

abbrev Surface (k : ℕ) (ε : ℝ) := Metric.sphere (0 : Fin k → ℝ) ε

def antipode {ε : ℝ} (u : Surface k ε) : Surface k ε :=
  ⟨-u.val,by simp [Surface]⟩

def AntipodalCoincidence (k r : ℕ) (ε : ℝ) : Prop :=
  ∀ g : Surface k ε → Fin r → ℝ, Continuous g → ∃ u, g (antipode u) = g u

def Detects (m : Marking I) (D : Set (XYZ I → ℝ)) (r : ℕ) : Prop :=
  ∃ f : Fin r → (XYZ I → ℝ) → ℝ, (∀ j, Pseudoscalar m (locus m D) (f j)) ∧
    ∀ x ∈ locus m D, ∃ j, f j x ≠ 0

variable {m : Marking I} {D : Set (XYZ I → ℝ)}

theorem enough (labels : Function.Injective m.kind) (a b c : I)
    (e : Fin k ≃ {i : I // i ≠ a ∧ i ≠ b ∧ i ≠ c})
    (regular : ∀ x ∈ D, Independent a b c (decode x)) : Detects m D k := by
  refine ⟨fun j x => volumeAt a (decode x) b c (e j).val,fun j => ?_,?_⟩
  · have h := signed a b c m labels (e j).val
    exact ⟨h.continuous.mono (subset_univ _),
      fun x _ y _ => h.invariant x trivial y trivial,
      fun x _ y _ => h.reverse x trivial y trivial⟩
  rintro x ⟨hx,h⟩
  obtain ⟨i,hi⟩ := (detects a b c m labels x (regular x hx)).mp h
  exact ⟨e.symm i,by simpa using hi⟩

theorem obstruction {ε : ℝ} (coincide : AntipodalCoincidence k r ε)
    (X : Surface k ε → XYZ I → ℝ) (cont : Continuous X)
    (inside : ∀ u, X u ∈ locus m D)
    (mirror : ∀ u, orbit m false (X (antipode u)) = orbit m false (-X u)) :
    ¬ Detects m D r := by
  rintro ⟨f,p,nz⟩
  have cc : Continuous (fun u j => f j (X u)) :=
    continuous_pi fun j => (p j).continuous.comp_continuous cont inside
  obtain ⟨u,e⟩ := coincide _ cc
  obtain ⟨j,h⟩ := nz (X u) (inside u)
  have a := (p j).reverse _ (inside u) _ (inside (antipode u)) (mirror u)
  have b : f j (X (antipode u)) = f j (X u) := congrFun e j
  exact h (by linarith only [a,b])

theorem height_sphere {ε : ℝ} (pos : 0 < ε)
    (X : Surface k ε → XYZ I → ℝ) (cont : Continuous X)
    (inside : ∀ u, X u ∈ D)
    (mirror : ∀ u, orbit m false (X (antipode u)) = orbit m false (-X u))
    (labels : Function.Injective m.kind) (a b c : I)
    (e : Fin k ≃ {i : I // i ≠ a ∧ i ≠ b ∧ i ≠ c})
    (regular : ∀ x ∈ D, Independent a b c (decode x))
    (heights : ∀ u j, u.val j ≠ 0 → volumeAt a (decode (X u)) b c (e j).val ≠ 0)
    (bu : ∀ j < k, AntipodalCoincidence k j ε) :
    Detects m D k ∧ ∀ j < k, ¬ Detects m D j := by
  refine ⟨enough labels a b c e regular,fun j hj =>
    obstruction (bu j hj) X cont (fun u => ⟨inside u,?_⟩) mirror⟩
  apply (detects a b c m labels _ (regular _ (inside u))).mpr
  have nonzero : u.val ≠ 0 := by
    intro h
    have a : ‖u.val‖ = ε := by simp [Surface]
    rw [h,norm_zero] at a
    exact pos.ne a
  obtain ⟨i,ne⟩ := Function.ne_iff.mp nonzero
  exact ⟨e i,heights u i ne⟩

assert_kernel_only enough
assert_kernel_only obstruction
assert_kernel_only height_sphere
end Anchor
end TetraStereo.Combinatorics.Universal.Choice.Orbit
