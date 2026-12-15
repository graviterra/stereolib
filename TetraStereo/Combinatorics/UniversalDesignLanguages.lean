import TetraStereo.Combinatorics.UniversalDesignClasses
import TetraStereo.Combinatorics.UniversalDesignSpatial

/-!
# Recovering a statistic of an entire spatial language

A report speaks about the shared design. A full language has its own
formula even for words with no drawings, and one report can fit several
languages. Report chains can force identical answers without a shared
report at the two ends.
-/
namespace TetraStereo.Combinatorics.Universal.Design
open UniversalStereo Noise Choice HexagonCage.Runtime
variable {I P W ι : Type} [DecidableEq I] [DecidableEq P] (atoms : List I)
  (cs : W → List (Constraint I)) (law : Formula (UniversalStereo.Coord I ⊕ P))
  (ps : List P) (ws : List W) (D : Formula P) (T : Table W)

theorem synth_joint (full : ∀ i, i ∈ atoms) (hp : ∀ i, i ∈ ps) (hw : ∀ i, i ∈ ws)
    {r} (h : (synth atoms cs law ps ws D T).out = some r) :
    ∃ u, States r u ∧ Matches cs law D T u ∧ (∀ i, IsAlgebraic ℚ (u i)) ∧
      ∀ w, let query := draw (coordinates atoms) ps (spatial atoms cs law) r w
           (query.out = none ↔ ¬∃ p, Pose cs law u w p) ∧
           ∀ s, query.out = some s →
             (∃! a, States s a) ∧ ∀ a, States s a → a ∘ Sum.inr = u ∧
               Pose cs law u w (decode (a ∘ Sum.inl)) ∧ ∀ j, IsAlgebraic ℚ (a j) := by
  rw [(synth_spec ..).1] at h
  obtain ⟨u,e,f,g,k⟩ := joint _ _ _ _ (covers_coordinates atoms full) hp hw h
  refine ⟨u,e,?_,g,fun w => ⟨?_,?_⟩⟩
  · simpa only [fits,Matches,possible_iff atoms cs law full] using f
  · simpa only [possible_iff atoms cs law full] using (k w).1
  intro s hs
  obtain ⟨unique,ok⟩ := (k w).2 s hs
  refine ⟨unique,fun a ha => ?_⟩
  obtain ⟨p,q,b⟩ := ok a ha
  refine ⟨p,(spatial_iff atoms cs law full u w _).mp ?_,b⟩
  have eq : Sum.elim (a ∘ Sum.inl) u = a := by
    funext j
    cases j with
    | inl => rfl
    | inr i => exact (congrFun p i).symm
  rwa [eq]

def language (L : W → Bool) :=
  region (coordinates atoms) ps ws (spatial atoms cs law) D (fun w => some (L w))

variable (sensor : Sensor P ι) [Fintype ι] (t : ℕ)
  (full : ∀ i, i ∈ atoms) (hp : ∀ i, i ∈ ps) (hw : ∀ i, i ∈ ws)

include full hp hw in
theorem reports_iff (r : ℝ) (L : W → Bool) (z : ι → ℝ) :
    reports (language atoms cs law ps ws D) sensor t r L z ↔
      ∃ u, D.Holds u ∧ (∀ w, (∃ p, Pose cs law u w p) ↔ L w = true) ∧
        Fits t (tol sensor r) (signal sensor u) z := by
  simp only [reports,Explains,Noise.image,Set.mem_setOf_eq,language,
    region_iff _ _ _ (covers_coordinates atoms full) hp hw,fits,Option.some.injEq,
    possible_iff atoms cs law full]
  constructor
  · rintro ⟨a,⟨u,⟨d,h⟩,rfl⟩,v⟩
    exact ⟨u,d,fun w => h w _ rfl,v⟩
  rintro ⟨u,d,h,v⟩
  exact ⟨_,⟨u,⟨d,fun w _ e => e ▸ h w⟩,rfl⟩,v⟩

/-- Three labels with unit error and exact signals 0, 2 and 4. -/
def chain (j : Fin 3) (z : Unit → ℝ) := |(j.val:ℝ)*2 - z ()| ≤ 1

theorem chain_test {Y : Type} (q : Fin 3 → Y) :
    ¬ touches chain 0 2 ∧ (DecodesAll chain q → q 0 = q 2) := by
  constructor
  · rintro (h|⟨z,a,b⟩)
    · exact absurd h (by decide)
    norm_num [chain,abs_le] at a b
    linarith
  intro h
  apply (invariant chain q [1]).mp h 0 2
  exact Or.inr ⟨Or.inr ⟨fun _ => 1,by norm_num [chain],by norm_num [chain]⟩,
    Or.inr ⟨fun _ => 3,by norm_num [chain],by norm_num [chain]⟩⟩

assert_kernel_only synth_joint
assert_kernel_only reports_iff
assert_kernel_only chain_test
end TetraStereo.Combinatorics.Universal.Design
