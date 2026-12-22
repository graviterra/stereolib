import TetraStereo.Gaussian.ShearHatCuts
import TetraStereo.Gaussian.ShearRational
import TetraStereo.Gaussian.ShearCompare

/-!
# Graviterra — separating the real score cuts by countably many rational tests

For fixed frame coordinates (which can vary with depth), one rational choice
per frame simultaneously approximates the real weights and threshold in the
dimension metric. The bound works along every cofinal ultrafilter.
-/

noncomputable section
namespace Graviterra.Shear
open Filter Hat

lemma Test.displacement_comm (p q : Test) (N : ℕ) :
    p.displacement q N = q.displacement p N := by
  have e : p.Bad q N ≃ q.Bad p N :=
    { toFun := fun x => ⟨x.val,fun h => x.property h.symm⟩
      invFun := fun x => ⟨x.val,fun h => x.property h.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Test.displacement, Test.displacement, Nat.card_congr e]

abbrev Frames (I : Type) := (n : ℕ) → I → Frame (depth n)
abbrev Tests (I : Type) := ℕ → I → Test

variable {I : Type} (B : Frames I) (p q : Tests I)

def tested : Cuts I := fun n i =>
  ⟨B n i,(p n i).score,(p n i).threshold (depth n)⟩

abbrev Changes (J : Type) (n : ℕ) :=
  J → (i : I) → (p n i).Bad (q n i) (depth n) → R (depth n)

def changes (J : Type) (n : ℕ) (x : J → Alphabet I n) : Changes p q J n :=
  fun j i w => (B n i).coords (slots n) (x j i) w.val

theorem changes_sub (J : Type) (n : ℕ) (x y : J → Alphabet I n)
    (hx : x ∈ inputs (tested B p) J n) (hy : y ∈ inputs (tested B p) J n)
    (e : changes B p q J n x = changes B p q J n y) :
    x-y ∈ inputs (tested B q) J n := by
  intro j i w hw
  change (B n i).coords (slots n) (x j i - y j i) w = 0
  rw [map_sub, Pi.sub_apply, sub_eq_zero]
  by_cases h : (p n i).score.value w < (p n i).threshold (depth n)
  · exact (hx j i w h).trans (hy j i w h).symm
  refine congrFun (congrFun (congrFun e j) i) ⟨w,fun eq => ?_⟩
  exact (not_le.mpr hw) (sub_nonneg.mp (eq.mp (sub_nonneg.mpr (le_of_not_gt h))))

variable (J : Type) [Fintype J] [Fintype I] [Nonempty I]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)

def testLabel := frameCut (tested B p) J u hu

theorem spread_le_changes (n : ℕ) {r : ℝ}
    (h : ∀ i, (p n i).displacement (q n i) (depth n) ≤ r) :
    spread (testLabel B p J u hu) (testLabel B q J u hu) n ≤ Fintype.card J * r := by
  refine (size_spread_record (Alphabet I n) _ _ (changes B p q J n)
    (changes_sub B p q J n)).trans ?_
  exact size_records (E := Core n) (J := J) (card_stage (depth n) (slots n))
    (Nat.succ_pos _) (fun i => (p n i).Bad (q n i) (depth n)) h

/-- The dimension metric used by the scalar exchange theorem, on hats. -/
def separation {S : System} {K : Type} (P Q : Label S K) : ℝ :=
  dim P + dim Q - 2 * dim (P ⊓ Q)

theorem test_separation {r : ℝ}
    (h : ∀ᶠ n in along (gaussian I u hu),
      ∀ i, (p n i).displacement (q n i) (depth n) ≤ r) :
    separation (testLabel B p J u hu) (testLabel B q J u hu) ≤
      2 * Fintype.card J * r := by
  let P := testLabel B p J u hu
  let Q := testLabel B q J u hu
  have h₁ : dim P - dim (P ⊓ Q) ≤ Fintype.card J * r :=
    le_of_tendsto ((dim_tendsto P).sub (dim_tendsto (P ⊓ Q)))
      (h.mono fun n hn => spread_le_changes B p q J u hu n hn)
  have h₂ : dim Q - dim (Q ⊓ P) ≤ Fintype.card J * r :=
    le_of_tendsto ((dim_tendsto Q).sub (dim_tendsto (Q ⊓ P)))
      (h.mono fun n hn => spread_le_changes B q p J u hu n
        (fun i => (Test.displacement_comm ..).trans_le (hn i)))
  rw [inf_comm] at h₂
  change dim P + dim Q - 2 * dim (P ⊓ Q) ≤ _
  linarith only [h₁,h₂]

def weightedLabel (a : I → Test) := testLabel B (fun _ => a) J u hu

def rationalLabel (b : I → Params ℚ) := weightedLabel B J u hu (rational ∘ b)

/-- The same rational perturbation works at every arity and every ultrafilter. -/
theorem rational_approx (a : I → Test) {d : ℕ} (hd : 0 < d) :
    ∃ b : I → Params ℚ, ∀ (J : Type) [Fintype J] (u : Ultrafilter ℕ)
      (hu : (u : Filter ℕ) ≤ atTop),
      separation (weightedLabel B J u hu a) (rationalLabel B J u hu b) ≤
        26 * Fintype.card J / d := by
  choose b hb using fun i => (a i).rational_test hd
  refine ⟨b,fun K _ v hv => ?_⟩
  have h := test_separation B (fun _ => a) (fun _ => rational ∘ b) K v hv (r := 13/d)
    (((eventually_ge_atTop d).filter_mono hv).mono
      (fun n hn i => hb i (depth n) (hn.trans (Nat.le_succ n))))
  refine h.trans_eq ?_
  ring

theorem rational_dense (a : I → Test) {ε : ℝ} (he : 0 < ε) :
    ∃ b : I → Params ℚ,
      separation (weightedLabel B J u hu a) (rationalLabel B J u hu b) < ε := by
  obtain ⟨d,hd⟩ := exists_nat_gt (26 * (Fintype.card J : ℝ) / ε)
  have h : 0 < (d:ℝ) := lt_of_le_of_lt (by positivity) hd
  obtain ⟨b,hb⟩ := rational_approx B a (Nat.cast_pos.mp h)
  refine ⟨b,(hb J u hu).trans_lt ((div_lt_iff₀ h).mpr ?_)⟩
  rwa [mul_comm ε, ← div_lt_iff₀ he]

#print axioms changes_sub
#print axioms test_separation
#print axioms rational_approx
#print axioms rational_dense

end Graviterra.Shear
end
