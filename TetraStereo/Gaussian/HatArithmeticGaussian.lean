import TetraStereo.Gaussian.HatArithmeticExtrema
import TetraStereo.Gaussian.HatArithmeticStrict

/-!
# Graviterra — arithmetic center and extremal tests on the Gaussian model

The tensor stage and the product over frames are powers of the same
dyadic alphabet. On the resulting function space, the algebra of all
arithmetic graphs and the algebra of arithmetic predicate preservers
have the same center, described by central scalar fractions.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Filter Set

section General

variable {S : System} {N : ℕ → ℕ}

theorem Dyadic.presented (d : Dyadic S N) : Presented S := by
  intro n
  obtain ⟨I,_,⟨e⟩⟩ := d.free n
  exact ⟨2^(N n),((Presents.cyclic _).power I).equiv e.symm⟩

variable [Module ℚ (Space S)]

theorem preserves_iff (T : Module.End ℚ (Space S)) :
    Preserves T ↔ EndPreserves (table S) T := by
  constructor
  · intro hp I _ P hP x hx
    obtain ⟨Q,rfl⟩ := (show Named P from hP)
    exact hp Q x hx
  exact fun hp _ _ Q x hx => hp (show Named (hat Q) from ⟨Q,rfl⟩) x hx

theorem centers (d : Dyadic S N) (hn : Tendsto N (along S) atTop) :
    (graphs S ∩ (graphs S).centralizer = {T : Module.End ℚ (Space S) | Fraction N T}) ∧
    (preservers S ∩ (preservers S).centralizer = {T : Module.End ℚ (Space S) | Fraction N T}) := by
  rw [graphs_commutant S d.presented,preservers_commutant,inter_comm (preservers S)]
  have he : graphs S ∩ preservers S = {T : Module.End ℚ (Space S) | Fraction N T} := by
    ext T
    change HasGraph T ∧ EndPreserves (table S) T ↔ Fraction N T
    rw [← preserves_iff,← central_preservation d hn,central_iff d hn]
  exact ⟨he,he⟩

end General

theorem stage_free (N m : ℕ) : Free N (Shear.Stage N m) := by
  induction m with
  | zero => exact Free.cyclic N
  | succ m ih =>
    have pair := ih.prod ih
    have half := pair.prod pair
    exact half.prod half

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)

theorem gaussian_dyadic : Dyadic (Shear.gaussian I u hu) Shear.depth where
  pos n := Nat.succ_pos n
  free n := (stage_free (Shear.depth n) (Shear.slots n)).power I

theorem depth_diverges : Tendsto Shear.depth (along (Shear.gaussian I u hu)) atTop :=
  (tendsto_add_atTop_nat 1).mono_left hu

theorem gaussian_graph (T : Shear.Gaussian I u hu → Shear.Gaussian I u hu) :
    HasGraph T ↔ ∃ (j : ℕ → ℕ) (B : Operators (Shear.gaussian I u hu)),
      Slow (Shear.gaussian I u hu) Shear.depth j ∧
      ∀ x, scalarSeq (Shear.gaussian I u hu) (digits j) (T x) =
        liftEnd (Shear.gaussian I u hu) B x :=
  graph_iff (gaussian_dyadic I u hu) T

theorem gaussian_central (T : Shear.Gaussian I u hu → Shear.Gaussian I u hu) :
    (IsCentral T ↔ Fraction Shear.depth T) ∧
    (IsCentral T ↔ HasGraph T ∧ Preserves T) ∧
    (HasGraph T ∧ Fixes T ↔ IsCentral T ∧ Function.Bijective T) := by
  have d := gaussian_dyadic I u hu
  have hn := depth_diverges I u hu
  exact ⟨central_iff d hn T,central_preservation d hn T,fixed_iff d hn T⟩

theorem gaussian_centers :
    let G := Shear.gaussian I u hu
    letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
    (graphs G ∩ (graphs G).centralizer = {T : Module.End ℚ (Space G) | Fraction Shear.depth T}) ∧
    (preservers G ∩ (preservers G).centralizer = {T : Module.End ℚ (Space G) | Fraction Shear.depth T}) := by
  let G := Shear.gaussian I u hu
  letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
  exact centers (gaussian_dyadic I u hu) (depth_diverges I u hu)

theorem gaussian_extrema {T : Shear.Gaussian I u hu → Shear.Gaussian I u hu} (ht : HasGraph T) :
    let G := Shear.gaussian I u hu
    ∃ (Z : Space G → Space G) (C : Operators G), IsCentral Z ∧
      (∀ Y, IsCentral Y → distance T Z ≤ distance T Y) ∧
      (∀ U, HasGraph U → bracketRank T U ≤ bracketRank T (liftEnd G C)) ∧
      distance T Z ≤ bracketRank T (liftEnd G C) ∧
      bracketRank T (liftEnd G C) ≤ 2 * distance T Z :=
  extrema (gaussian_dyadic I u hu) (depth_diverges I u hu) ht

#print axioms centers
#print axioms gaussian_dyadic
#print axioms gaussian_graph
#print axioms gaussian_central
#print axioms gaussian_centers
#print axioms gaussian_extrema

end Graviterra.Hat.Arithmetic
