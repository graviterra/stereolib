import TetraStereo.Combinatorics.UniversalMolClarOuterCone
import TetraStereo.Combinatorics.UniversalMolClarFourMinimum

/-! # One additional scalar is necessary against arbitrary physical states -/
namespace TetraStereo.Clar.Outer
open Finset Quantum Matching Support Four Inertia
open scoped Classical ComplexConjugate
noncomputable section
open Parity
variable {I T : Type*} [Fintype I] {E : I → I → Prop} {w : Pair E → ℝ}

def origin (w : Pair E → ℝ) (x : Labels E) : ℝ := Option.elim x 0 w
theorem center (w : Pair E → ℝ) : widen E (origin w) = cone E w := by
  change cone E w + (0 : ℝ) • gram (outside I) = _
  rw [zero_smul,add_zero]

theorem perturb (p : ∀ j, 0 < w j) (a : Labels E → ℝ) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∀ j, 0 ≤ (origin w + ε • a) j := by
  by_cases n : 0 ≤ a none
  · obtain ⟨ε,pos,g⟩ := shift_pos w (a ∘ some) p
    refine ⟨ε,pos.ne',?_⟩
    rintro (_|j)
    · exact add_nonneg le_rfl (mul_nonneg pos.le n)
    exact g j
  obtain ⟨ε,pos,g⟩ := shift_pos w (-(a ∘ some)) p
  refine ⟨-ε,neg_ne_zero.mpr pos.ne',?_⟩
  rintro (_|j)
  · exact add_nonneg le_rfl (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr pos.le) (le_of_not_ge n))
  simpa [origin,smul_eq_mul] using g j

def Resolves (X : Obs (Bits I)) (L : T → Reading I) :=
  ∀ Y, All Y → (∀ i, L i X = L i Y) → X = Y
def Complete (E : I → I → Prop) (L : T → Reading I) :=
  ∀ X, Data E X → Resolves X L

def augmented (E : I → I → Prop) (L : T → Reading I) :=
  (LinearMap.pi fun j : Option T => Option.elim j mass L).comp (widen E)

theorem lower_at [Nonempty I] [Fintype T] (c : Chart E)
    (p : ∀ j, 0 < w j) (h : mass (cone E w) = 1)
    {L : T → Reading I} (ok : Resolves (cone E w) L) :
    Fintype.card (Drawing E)^2 ≤ Fintype.card T := by
  rw [←center] at ok h
  have inj : Function.Injective (augmented E L) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨e,ne,good⟩ := perturb p a
    have z : augmented E L (origin w + e • a) = augmented E L (origin w) := by
      rw [map_add,map_smul,ha,smul_zero,add_zero]
    have u : mass (widen E (origin w + e • a)) = mass (widen E (origin w)) := congrFun z none
    have eq := ok _ (all _ good (u.trans h)) fun i => (congrFun z (some i)).symm
    have t := (widen_inj c eq).symm
    exact (smul_eq_zero.mp (add_left_cancel (t.trans (add_zero _).symm))).resolve_left ne
  have k := LinearMap.finrank_le_finrank_of_injective (f := augmented E L) inj
  simpa [Module.finrank_pi,Labels,Pair,pow_two] using k

theorem lower [Nonempty I] [Fintype T] (c : Chart E)
    {L : T → Reading I} (ok : Complete E L) :
    Fintype.card (Drawing E)^2 ≤ Fintype.card T := by
  by_cases ne : Nonempty (Drawing E)
  · obtain ⟨w,p,h⟩ := interior c ne
    exact lower_at c p h (ok _ (data w (fun i => (p i).le) h))
  haveI := not_nonempty_iff.mp ne
  simp

def distinguishes (X : Obs (Bits I)) (P : Plan (Reading I)) :=
  ∀ Y, All Y → Plan.record (answers X) P = Plan.record (answers Y) P → X = Y

theorem adaptive [Nonempty I] (c : Chart E) (ne : Nonempty (Drawing E)) :
    ∃ X, Data E X ∧ ∀ P : Plan (Reading I), distinguishes X P →
      Fintype.card (Drawing E)^2 ≤ (Plan.visited (answers X) P).card := by
  obtain ⟨w,p,h⟩ := interior c ne
  refine ⟨cone E w,data w (fun i => (p i).le) h,fun P k => ?_⟩
  let S := Plan.visited (answers (cone E w)) P
  have ok : Resolves (cone E w) (fun i : ↥S => i.val) := by
    intro Y d hit
    apply k _ d
    exact (Plan.record_iff _ _ _).mpr (fun i hi => hit ⟨i,hi⟩)
  simpa only [Fintype.card_coe] using lower_at c p h ok

assert_kernel_only lower_at
assert_kernel_only lower
assert_kernel_only adaptive
end
end TetraStereo.Clar.Outer
