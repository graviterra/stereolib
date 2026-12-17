import TetraStereo.Combinatorics.FourLawQDecode

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Fold
open Select
open scoped Classical
variable [Fact p.Prime] {x y : ZMod p → Bool} {k : ℕ}

def Uniform (b : Paint) := b = (b.1,b.1,b.1)
abbrev Varied := {b : Paint // ¬ Uniform b}
abbrev Code (p : ℕ) := Bool ⊕ (ZMod p × Varied)

def realize (p : ℕ) : Code p → ZMod p → Bool
  | .inl b => fun _ => b
  | .inr (c,b) => draw p c b.val

theorem different (hq : ((p-1)/2).Prime) (large : 7 ≤ p) (c : ZMod p) (b : Varied) :
    ¬ ∀ i j, draw p c b.val i = draw p c b.val j := by
  intro h
  apply b.property
  rw [← sample_draw hq large c b.val]
  unfold Uniform sample
  rw [h (c+1) c,h (c+ -1) c]

theorem injective (hq : ((p-1)/2).Prime) (large : 7 ≤ p) :
    Function.Injective (realize p) := by
  rintro (u|⟨c,b⟩) (v|⟨d,e⟩) eq
  · exact congrArg Sum.inl (show u = v from congrFun eq 0)
  · exact False.elim (different hq large d e (fun i j =>
      (congrFun eq i).symm.trans (congrFun eq j)))
  · exact False.elim (different hq large c b (fun i j =>
      (congrFun eq i).trans (congrFun eq j).symm))
  change draw p c b.val = draw p d e.val at eq
  have same : c = d := by
    by_contra ne
    exact different hq large c b (centers large (draw_centered large c b.val)
      (by rw [eq];exact draw_centered large d e.val) ne)
  subst d
  have matchb := congrArg (fun x => sample x c) eq
  dsimp only at matchb
  rw [sample_draw hq large,sample_draw hq large] at matchb
  rw [Subtype.ext matchb]

theorem parametrization (hq : ((p-1)/2).Prime) (large : 7 ≤ p) (x : ZMod p → Bool) :
    ¬ Selectable x ↔ ∃ w : Code p, realize p w = x := by
  rw [failure_iff_center hq large]
  constructor
  · rintro ⟨c,h⟩
    have e := draw_sample hq large (x := x) (c := c) h
    by_cases u : Uniform (sample x c)
    · refine ⟨.inl (sample x c).1,?_⟩
      rw [u] at e
      refine Eq.trans ?_ e
      funext i
      simp [realize,draw]
    exact ⟨.inr (c,⟨sample x c,u⟩),e⟩
  rintro ⟨w,rfl⟩
  rcases w with u|⟨c,b⟩
  · exact ⟨0,fun _ => rfl⟩
  exact ⟨c,draw_centered large _ _⟩

assert_kernel_only injective
assert_kernel_only parametrization

end Fold
end Spectral

end Law

end
end TetraStereo.Four
