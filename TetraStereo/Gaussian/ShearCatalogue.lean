import TetraStereo.Gaussian.ShearFrozen
import TetraStereo.Gaussian.ShearParity
import Mathlib.Data.Rat.Encodable

/-!
# Graviterra — a countable catalogue for all weighted cuts

The basis is arbitrary at every depth. Only its reduction modulo two survives,
and each sequence of reductions has a single value on the ultrafilter. The
same catalogue of rational coefficients and binary matrices therefore works
for every family of depth-dependent frames, weights and thresholds.
-/

noncomputable section
namespace Graviterra.Shear
open Filter Hat

/-- Pick a realization at a given depth if one exists, defaulting to the
standard frame for residue matrices that are not realized. -/
def liftFrame (n : ℕ) (r : Residue) : Frame (depth n) := by
  classical
  exact if h : ∃ F : Frame (depth n), F.parity = r then h.choose
    else ⟨1,1,one_mul _,one_mul _⟩

lemma lift_parity {n : ℕ} (F : Frame (depth n)) :
    (liftFrame n F.parity).parity = F.parity := by
  have h : ∃ G : Frame (depth n), G.parity = F.parity := ⟨F,rfl⟩
  rw [liftFrame, dif_pos h]
  exact h.choose_spec

abbrev Code (I : Type) := (I → Residue) × (I → Params ℚ)

theorem code_countable (I : Type) [Finite I] : Countable (Code I) := inferInstance

variable {I : Type} [Fintype I] [Nonempty I] (B C : Frames I) (p : Tests I)
  (J : Type) [Fintype J] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)

def prototype (r : I → Residue) : Frames I := fun n i => liftFrame n (r i)

omit [Nonempty I] in
lemma parity_limit : ∃ r : I → Residue,
    ∀ᶠ n in (u : Filter ℕ), ∀ i, (B n i).parity = (prototype r n i).parity := by
  have hh : ∀ᶠ n in (u : Filter ℕ), ∃ r : I → Residue, ∀ i, (B n i).parity = r i :=
    Eventually.of_forall (fun n => ⟨fun i => (B n i).parity,fun _ => rfl⟩)
  obtain ⟨r,hr⟩ := Ultrafilter.eventually_exists_iff.mp hh
  refine ⟨r,hr.mono (fun n hn i => ?_)⟩
  rw [prototype, ← hn i, lift_parity]

theorem test_sub_of_parity
    (h : ∀ᶠ n in (u : Filter ℕ), ∀ i, (B n i).parity = (C n i).parity) :
    hat (testLabel B p J u hu) ⊆ hat (testLabel C p J u hu) := by
  let P := testLabel B p J u hu
  let Q := testLabel C p J u hu
  have bound : dim P - dim (P ⊓ Q) ≤ 0 := by
    refine le_of_tendsto_of_tendsto ((dim_tendsto P).sub (dim_tendsto (P ⊓ Q)))
      (reports_tiny (tested B p) J u hu) (h.mono fun n hn => ?_)
    apply size_spread_record (Alphabet I n) (P n) (Q n) (reports (tested B p) J n)
    intro x y hx hy e j i
    exact Frame.switch (B n i) (C n i) (hn i)
      (p n i).score ((p n i).threshold (depth n)) (hx j i) (hy j i)
      (congrFun (congrFun e j) i)
  exact hat_le_of_dim P Q (le_antisymm (sub_nonpos.mp bound) (dim_mono inf_le_left))

theorem test_eq_of_parity
    (h : ∀ᶠ n in (u : Filter ℕ), ∀ i, (B n i).parity = (C n i).parity) :
    hat (testLabel B p J u hu) = hat (testLabel C p J u hu) :=
  Set.Subset.antisymm (test_sub_of_parity B C p J u hu h)
    (test_sub_of_parity C B p J u hu (h.mono fun _ hn i => (hn i).symm))

def catalogue (c : Code I) := rationalLabel (prototype c.1) J u hu c.2

lemma separation_congr {S : System} {K : Type} [Fintype K] {P P' : Label S K}
    (Q : Label S K) (h : hat P = hat P') :
    separation P Q = separation P' Q := by
  have hm : hat (P ⊓ Q) = hat (P' ⊓ Q) := by rw [hat_inf, hat_inf, h]
  rw [separation, separation, dim_eq_hat h, dim_eq_hat hm]

theorem catalogue_dense {ε : ℝ} (he : 0 < ε) :
    ∃ c : Code I, separation (testLabel B p J u hu) (catalogue J u hu c) < ε := by
  obtain ⟨a,ha⟩ := frozen u hu p
  obtain ⟨r,hr⟩ := parity_limit B u
  have same := (test_eq_of_parity B (prototype r) p J u hu hr).trans (ha _ J)
  obtain ⟨b,hb⟩ := rational_dense (prototype r) J u hu a he
  exact ⟨(r,b),(separation_congr _ same).trans_lt hb⟩

#print axioms code_countable
#print axioms parity_limit
#print axioms test_eq_of_parity
#print axioms catalogue_dense

end Graviterra.Shear
end
