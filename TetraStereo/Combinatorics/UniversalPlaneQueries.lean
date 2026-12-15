import TetraStereo.Combinatorics.UniversalPlaneRecovery
import Mathlib.Logic.Equiv.Option
import Mathlib.Data.Finite.Card

/-!
# The minimum number of additional exact pair readings

A certificate need only isolate a single specified true table.
Thus the lower bound applies even to the realized transcript of an
adaptive strategy, with no uniform choice of pairs assumed. A fixed
star of readings attains the bound for every true table on these rows.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
noncomputable section
variable {I J : Type} (F : Frame I) (E : I → I → Prop)
  (hu : 0 < F.u) (hw : 0 < F.w) (r : F.Realization)

def Isolates (q : J → I × I) :=
  ∀ T : F.Completions E r,
    (∀ j, T.val.val (q j).1 (q j).2 = ‖r.val (q j).1-r.val (q j).2‖^2) →
      T = F.baseTable E r

def Silent (q : J → I × I) (b : F.Part E → Bool) :=
  ∀ j (h : 0 < F.h (q j).1) (k : 0 < F.h (q j).2),
    b (F.part E (q j).1 h) = b (F.part E (q j).2 k)

include hu hw in
theorem isolates_iff (q : J → I × I) :
    F.Isolates E r q ↔
      ∀ b, F.Silent E q b → ∀ x y, b x = b y := by
  constructor
  · intro isolate b silent x y
    obtain ⟨i,hi,rfl⟩ := F.part_surj E x
    obtain ⟨j,hj,rfl⟩ := F.part_surj E y
    have e := isolate (F.restored E hu hw r b)
      (fun k => (F.restored_pair E hu hw r b _ _).mpr (silent k))
    apply (F.restored_pair E hu hw r b i j).mp _ hi hj
    rw [e]
    rfl
  intro same T known
  obtain ⟨b,rfl⟩ := F.restored_surj E hu hw r T
  have h := same b (fun k => (F.restored_pair E hu hw r b _ _).mp (known k))
  apply Subtype.ext
  apply Subtype.ext
  funext i j
  exact (F.restored_pair E hu hw r b i j).mpr (fun _ _ => h _ _)

/-- Equality of the two endpoint bits is the only information in a reading. -/
def answerBit (b : F.Part E → Bool) (p : I × I) : Bool :=
  if h : 0 < F.h p.1 then
    if k : 0 < F.h p.2 then b (F.part E p.1 h) ^^ b (F.part E p.2 k)
    else false
  else false

private theorem cross (a b c d : Bool) (e : (a ^^ b) = (c ^^ d)) :
    (a ^^ c) = (b ^^ d) := by decide +revert

include hu hw in
theorem transcript_injective (q : J → I × I) (iso : F.Isolates E r q) (x : F.Part E) :
    Function.Injective (fun b : F.Part E → Bool => (F.answerBit E b ∘ q,b x)) := by
  intro b c eq
  obtain ⟨same,atX⟩ := Prod.mk.inj eq
  have h : F.Silent E q (fun v => b v ^^ c v) := by
    intro j hj hk
    have e := congrFun same j
    simp only [Function.comp_apply,answerBit,dif_pos hj,dif_pos hk] at e
    exact cross _ _ _ _ e
  funext y
  have e := (F.isolates_iff E hu hw r q).mp iso _ h y x
  simp [atX] at e
  exact e

include hu hw in
theorem query_lower [Finite I] [Finite J] (q : J → I × I) (iso : F.Isolates E r q) :
    Nat.card (F.Part E) - 1 ≤ Nat.card J := by
  letI := F.part_finite E
  rcases isEmpty_or_nonempty (F.Part E) with empty | ⟨⟨x⟩⟩
  · simp
  have bound := Nat.card_le_card_of_injective _ (F.transcript_injective E hu hw r q iso x)
  rw [Nat.card_fun,Nat.card_prod,Nat.card_fun,show Nat.card Bool = 2 by simp,← pow_succ] at bound
  have le : Nat.card (F.Part E) ≤ Nat.card J + 1 :=
    (pow_le_pow_iff_right₀ (show (1:ℕ) < 2 by decide)).mp bound
  omega

include hu hw in
theorem query_star [Finite I] :
    ∃ (J : Type) (_ : Finite J) (q : J → I × I),
      Nat.card J = Nat.card (F.Part E) - 1 ∧ ∀ p : F.Realization, F.Isolates E p q := by
  classical
  letI := F.part_finite E
  rcases isEmpty_or_nonempty (F.Part E) with empty | ⟨⟨x⟩⟩
  · refine ⟨Empty,inferInstance,Empty.elim,by simp,?_⟩
    intro p
    exact (F.isolates_iff E hu hw p _).mpr (fun _ _ y => isEmptyElim y)
  choose i hi part_eq using F.part_surj E
  let J := {y : F.Part E // y ≠ x}
  have count := Nat.card_congr (Equiv.optionSubtypeNe x)
  rw [Finite.card_option] at count
  refine ⟨J,inferInstance,fun y => (i y.val,i x),?_,?_⟩
  · unfold J
    omega
  intro p
  apply (F.isolates_iff E hu hw p _).mpr
  intro b silent y z
  have pin (v : F.Part E) : b v = b x := by
    by_cases eq : v = x
    · rw [eq]
    have e : b (F.part E (i v) (hi v)) = b (F.part E (i x) (hi x)) :=
      silent ⟨v,eq⟩ (hi v) (hi x)
    rwa [part_eq,part_eq] at e
  exact (pin y).trans (pin z).symm

assert_kernel_only isolates_iff
assert_kernel_only transcript_injective
assert_kernel_only query_lower
assert_kernel_only query_star
end
end TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
