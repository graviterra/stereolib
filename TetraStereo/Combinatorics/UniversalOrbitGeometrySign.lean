import TetraStereo.Combinatorics.UniversalOrbitGeometrySignAction
import TetraStereo.Combinatorics.UniversalOrbitGeometryMirror

/-!
# A criterion for a single continuous handedness sign

A pseudoscalar is constant on proper marked classes and reverses
on mirror partners. It may be defined just on the chiral locus. A
bypass forces every such continuous function through zero at a chiral
configuration. Conversely, for a symmetric domain with locally path
connected chiral locus, absence of a bypass suffices to assign either
+1 or −1 continuously. The choices of signs on different pairs of
components need not be unique.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror
open Set Filter Topology UniversalStereo

variable {I : Type} {m : Marking I} {x y : XYZ I → ℝ} {D : Set (XYZ I → ℝ)}
  {f : (XYZ I → ℝ) → ℝ}

structure Pseudoscalar (m : Marking I) (D : Set (XYZ I → ℝ)) (f : (XYZ I → ℝ) → ℝ) : Prop where
  continuous : ContinuousOn f D
  invariant : ∀ x ∈ D, ∀ y ∈ D, orbit m false x = orbit m false y → f y = f x
  reverse : ∀ x ∈ D, ∀ y ∈ D, orbit m false y = orbit m false (-x) → f y = -f x

/-- No symmetry or semialgebraicity assumption is needed in this direction. -/
theorem Pseudoscalar.path_zero (p : Pseudoscalar m D f)
    (e : orbit m false y = orbit m false (-x)) (γ : Path x y) (ok : ∀ t, γ t ∈ D) :
    ∃ t, f (γ t) = 0 := by
  have h : JoinedIn D x y := ⟨γ,ok⟩
  have flip := p.reverse x h.source_mem y h.target_mem e
  have cont : Continuous (fun t => f (γ t)) :=
    p.continuous.comp_continuous γ.continuous ok
  have zero : 0 ∈ range (fun t => f (γ t)) := by
    rcases le_total (f x) 0 with l|l
    · apply intermediate_value_univ 0 1 cont
      simp only [Path.source,Path.target,mem_Icc]
      exact ⟨l,by linarith only [flip,l]⟩
    apply intermediate_value_univ 1 0 cont
    simp only [Path.source,Path.target,mem_Icc]
    exact ⟨by linarith only [flip,l],l⟩
  exact zero

theorem Pseudoscalar.no_bypass (p : Pseudoscalar m (locus m D) f)
    (nz : ∀ x ∈ locus m D, f x ≠ 0) : ∀ x ∈ D, ¬ bypass m D x := by
  rintro x _ ⟨y,e,γ,ok⟩
  obtain ⟨t,h⟩ := p.path_zero e γ ok
  exact nz _ (ok t) h

theorem continuous_of_components [LocPathConnectedSpace D]
    (h : ∀ x y, JoinedIn D x y → f x = f y) : ContinuousOn f D := by
  rw [continuousOn_iff_continuous_restrict,continuous_iff_continuousAt]
  intro x
  apply (continuousAt_const (y := f x.val)).congr
  filter_upwards [(IsOpen.pathComponent x).mem_nhds (mem_pathComponent_self x)] with y hy
  exact h x y ((joinedIn_iff_joined x.property y.property).mpr hy)

section Choice

/-- Fix one of the two orientations on each pair of distinct sets. -/
noncomputable def orient {A : Type} (a b : A) : ℝ :=
  if embeddingToCardinal a < embeddingToCardinal b then 1 else -1

theorem orient_flip {A : Type} {a b : A} (e : a ≠ b) : orient b a = -orient a b := by
  have ne := embeddingToCardinal.injective.ne e
  rcases lt_or_gt_of_ne ne with h|h
  · simp [orient,h,h.not_gt]
  simp [orient,h,h.not_gt]

noncomputable def sign (m : Marking I) (D : Set (XYZ I → ℝ)) (x : XYZ I → ℝ) : ℝ :=
  orient (reached m D x) (reached m D (-x))

theorem sign_unit (m : Marking I) (D : Set (XYZ I → ℝ)) (x : XYZ I → ℝ) :
    sign m D x = 1 ∨ sign m D x = -1 := by
  unfold sign orient
  split <;> simp

theorem Stable.sign_invariant (s : Stable m D) (e : orbit m false x = orbit m false y) :
    sign m D y = sign m D x := by
  rw [sign,sign,s.reached_eq e,s.reached_eq (orbit_neg e)]

theorem Stable.sign_continuous [LocPathConnectedSpace D] (s : Stable m D) :
    ContinuousOn (sign m D) D := by
  apply continuous_of_components
  intro u v p
  rw [sign,sign,reached_path m p,reached_path m (s.neg p)]

theorem Stable.sign_pseudoscalar [LocPathConnectedSpace (locus m D)] (s : Stable m D)
    (absent : ∀ x ∈ D, ¬ bypass m D x) :
    Pseudoscalar m (locus m D) (sign m (locus m D)) := by
  refine ⟨s.onLocus.sign_continuous,fun _ _ _ _ e => s.onLocus.sign_invariant e,?_⟩
  intro u hu v _ e
  rw [s.onLocus.sign_invariant e.symm,sign,neg_neg]
  exact orient_flip ((s.bypass_iff hu).not.mp (absent u hu.1))

end Choice

theorem Stable.sign_iff [LocPathConnectedSpace (locus m D)] (s : Stable m D) :
    (∃ f, Pseudoscalar m (locus m D) f ∧ ∀ x ∈ locus m D, f x ≠ 0) ↔
    ∀ x ∈ D, ¬ bypass m D x := by
  constructor
  · rintro ⟨g,p,nz⟩
    exact p.no_bypass nz
  intro h
  refine ⟨_,s.sign_pseudoscalar h,fun x _ => ?_⟩
  rcases sign_unit m (locus m D) x with e|e <;> simp [e]

variable [DecidableEq I] [Fintype I] {atoms : List I} (full : ∀ i, i ∈ atoms)
include full

theorem locus_locPath (m : Marking I) (φ : Formula (XYZ I)) :
    LocPathConnectedSpace (locus m (domain φ)) := by
  let g := φ.and (selfF (mirrorF atoms m)).not
  have eq : locus m (domain φ) = domain g := by
    ext u
    simp only [g,locus,domain,Set.mem_setOf,Formula.Holds,selfF_iff,mirrorF_iff full,Chiral,ne_eq]
  rw [eq,← lift_domain g (fun _ : Unit => (0 : ℝ))]
  exact Energy.fibre_locPath _ _ (covers_coordinates atoms full) _

theorem sign_decision (m : Marking I) (φ : Formula (XYZ I)) (s : Stable m (domain φ)) :
    occurs atoms m φ .bypass = false ↔
    ∃ f, Pseudoscalar m (locus m (domain φ)) f ∧ ∀ x ∈ locus m (domain φ), f x ≠ 0 := by
  haveI := locus_locPath full m φ
  rw [s.sign_iff,← Bool.not_eq_true,occurs_iff m φ _ full]
  simp only [not_exists,not_and,Is]

assert_kernel_only Pseudoscalar.path_zero
assert_kernel_only Pseudoscalar.no_bypass
assert_kernel_only continuous_of_components
assert_kernel_only orient_flip
assert_kernel_only sign_unit
assert_kernel_only Stable.sign_invariant
assert_kernel_only Stable.sign_continuous
assert_kernel_only Stable.sign_pseudoscalar
assert_kernel_only Stable.sign_iff
assert_kernel_only locus_locPath
assert_kernel_only sign_decision

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror
