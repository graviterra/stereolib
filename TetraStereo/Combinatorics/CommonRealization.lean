import Mathlib.Data.Set.Lattice.Image
import Mathlib.Topology.Closure
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Pi
import TetraStereo.KernelOnly

/-! # Joint observations on realizations

An observation is a set of admissible realizations. A map sends each
realization to its reported state, for example its motion or symmetry class.
Observations of the same physical realization have a single witness before
this map is applied. The results allow infinite families and empty fibres.
-/

namespace TetraStereo.Combinatorics.CommonRealization

open Set

variable {X Y I : Type*}

/-- Exact membership after imposing all observations on one realization. -/
theorem mem_joint_image_iff (q : X → Y) (A : I → Set X) (y : Y) :
    y ∈ q '' (⋂ i, A i) ↔ ∃ x, q x = y ∧ ∀ i, x ∈ A i := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, rfl, mem_iInter.mp hx⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨x, mem_iInter.mpr hx, rfl⟩

/-- Separate witnesses always give an outer bound. -/
theorem joint_image_subset (q : X → Y) (A : I → Set X) :
    q '' (⋂ i, A i) ⊆ ⋂ i, q '' A i :=
  image_iInter_subset A q

/-- Equality holds precisely when every separately feasible state has a
common witness in its own fibre. This includes the empty family. -/
theorem joint_image_eq_iff (q : X → Y) (A : I → Set X) :
    q '' (⋂ i, A i) = (⋂ i, q '' A i) ↔
      ∀ y, (∀ i, ∃ x, q x = y ∧ x ∈ A i) →
        ∃ x, q x = y ∧ ∀ i, x ∈ A i := by
  constructor
  · intro h y hy
    apply (mem_joint_image_iff q A y).mp
    rw [h]
    apply mem_iInter.mpr
    intro i
    obtain ⟨x, he, hx⟩ := hy i
    exact ⟨x, hx, he⟩
  · intro h
    apply Subset.antisymm (joint_image_subset q A)
    intro y hy
    apply (mem_joint_image_iff q A y).mpr
    apply h y
    intro i
    obtain ⟨x, hx, he⟩ := mem_iInter.mp hy i
    exact ⟨x, he, hx⟩

/-- A saturated observation is constant on each fibre of the report. -/
def FibreSaturated (q : X → Y) (s : Set X) : Prop :=
  ∀ ⦃x x'⦄, q x = q x' → x ∈ s → x' ∈ s

/-- A new observation can be applied directly to any set of identifiers
by intersection exactly when it is constant on each identifier fibre. -/
theorem filter_identifiers_iff (q : X → Y) (U : Set X) :
    (∀ A : Set X, q '' (A ∩ U) = q '' A ∩ q '' U) ↔ FibreSaturated q U := by
  constructor
  · intro h x x' he hx
    have hit : q x' ∈ q '' ({x'} : Set X) ∩ q '' U :=
      ⟨⟨x', rfl, rfl⟩, ⟨x, hx, he⟩⟩
    rw [← h] at hit
    obtain ⟨w, ⟨hw, hu⟩, _⟩ := hit
    exact (show w = x' from hw) ▸ hu
  · intro hs A
    apply Subset.antisymm (image_inter_subset _ _ _)
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨z, hz, he⟩⟩
    exact ⟨x, ⟨hx, hs he hz⟩, rfl⟩

/-- Even an unrestricted update on identifier sets requires the same
condition. Two singletons in a split fibre are already indistinguishable. -/
theorem identifier_update_exists_iff (q : X → Y) (U : Set X) :
    (∃ update : Set Y → Set Y, ∀ A : Set X, update (q '' A) = q '' (A ∩ U)) ↔
      FibreSaturated q U := by
  constructor
  · rintro ⟨update, h⟩ x x' he hx
    have same : q '' ({x} : Set X) = q '' {x'} := by simp only [image_singleton, he]
    have hit : q x ∈ q '' (({x} : Set X) ∩ U) := ⟨x, ⟨rfl, hx⟩, rfl⟩
    rw [← h, same, h] at hit
    obtain ⟨w, ⟨hw, hu⟩, _⟩ := hit
    exact (show w = x' from hw) ▸ hu
  · intro hs
    exact ⟨fun ids => ids ∩ q '' U, fun A => ((filter_identifiers_iff q U).mpr hs A).symm⟩

/-- For saturated observations the only extra requirement is that the
reported state be realized. Keeping the range handles empty index types. -/
theorem joint_image_of_saturated (q : X → Y) (A : I → Set X)
    (hs : ∀ i, FibreSaturated q (A i)) :
    q '' (⋂ i, A i) = range q ∩ (⋂ i, q '' A i) := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨x, he, _⟩ := (mem_joint_image_iff q A y).mp hy
    exact ⟨⟨x, he⟩, joint_image_subset q A hy⟩
  · rintro _ ⟨⟨x, rfl⟩, h⟩
    refine (mem_joint_image_iff q A _).mpr ⟨x, rfl, fun i => ?_⟩
    obtain ⟨x', hx', he⟩ := mem_iInter.mp h i
    exact hs i he hx'

/-- With at least one observation, its witness supplies the range condition. -/
theorem joint_image_of_saturated_nonempty [Nonempty I] (q : X → Y) (A : I → Set X)
    (hs : ∀ i, FibreSaturated q (A i)) :
    q '' (⋂ i, A i) = (⋂ i, q '' A i) := by
  rw [joint_image_of_saturated q A hs]
  apply inter_eq_right.mpr
  intro y hy
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨x, _, he⟩ := mem_iInter.mp hy i
  exact ⟨x, he⟩

/-- Uniform preservation of binary intersections detects exactly injective
reports. Singleton observations detect every collision. -/
theorem image_inter_forall_iff_injective (q : X → Y) :
    (∀ s t : Set X, q '' (s ∩ t) = q '' s ∩ q '' t) ↔ Function.Injective q := by
  constructor
  · intro h x x' he
    have both : q x ∈ q '' ({x} : Set X) ∩ q '' ({x'} : Set X) :=
      ⟨⟨x, rfl, rfl⟩, ⟨x', rfl, he.symm⟩⟩
    rw [← h] at both
    obtain ⟨w, ⟨hw, hw'⟩, _⟩ := both
    exact (show w = x from hw).symm.trans (show w = x' from hw')
  · intro h s t
    exact image_inter h

/-- The constant report identifies two incompatible singleton observations. -/
theorem constant_report_strict :
    let q : Bool → Unit := fun _ => ()
    q '' (({false} : Set Bool) ∩ {true}) ⊂ q '' {false} ∩ q '' {true} := by
  dsimp only
  constructor
  · exact image_inter_subset _ _ _
  · intro h
    have hit := h (show () ∈ (fun _ : Bool => ()) '' {false} ∩
        (fun _ : Bool => ()) '' {true} from ⟨⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩⟩)
    obtain ⟨w, ⟨hw, hw'⟩, _⟩ := hit
    exact Bool.false_ne_true ((show w = false from hw).symm.trans (show w = true from hw'))

/-- Two records give the same report after every allowed observation. -/
def FutureEquivalent (q : X → Y) (tests : Set (Set X)) (A B : Set X) : Prop :=
  ∀ U ∈ tests, q '' (A ∩ U) = q '' (B ∩ U)

/-- Pulling a registered observation back to the decoded records and then
reporting gives the observed part of the decoder's range. -/
theorem decoded_test_image {D : Type*} (d : D → X) (q : X → Y) (U : Set X) :
    (q ∘ d) '' (d ⁻¹' U) = q '' (range d ∩ U) := by
  rw [image_comp, image_preimage_eq_inter_range, inter_comm]

/-- A decoder represents exactly the registered admissible realizations iff
it gives all their future reports, provided individual realizations may be
tested. Even a constant report distinguishes a singleton hit from a miss. -/
theorem decoded_range_eq_iff_test_reports {D : Type*} (d : D → X) (q : X → Y)
    (A : Set X) (tests : Set (Set X)) (singletons : ∀ x : X, {x} ∈ tests) :
    range d = A ↔ ∀ U ∈ tests, q '' (A ∩ U) = (q ∘ d) '' (d ⁻¹' U) := by
  constructor
  · intro h U _
    rw [decoded_test_image, h]
  · intro h
    ext x
    have hit := h {x} (singletons x)
    rw [decoded_test_image] at hit
    simpa only [image_nonempty, inter_singleton_nonempty] using
      (Iff.of_eq (congrArg Set.Nonempty hit.symm))

/-- Future reports distinguish every two sets of realizations exactly when
each realization can be isolated within its own report fibre by one allowed
test. The same test may isolate one realization in each of several fibres. -/
theorem future_tests_separate_iff_fibre_isolation (q : X → Y) (tests : Set (Set X)) :
    (∀ A B : Set X, FutureEquivalent q tests A B → A = B) ↔
      ∀ x : X, ∃ U ∈ tests, x ∈ U ∧ ∀ y ∈ U, q y = q x → y = x := by
  constructor
  · intro separate x
    by_contra missing
    push_neg at missing
    have same := separate univ {y | y ≠ x} (by
      intro U hU
      apply Subset.antisymm
      · rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
        by_cases he : y = x
        · subst y
          obtain ⟨z, hz, report, ne⟩ := missing U hU hy
          exact ⟨z, ⟨ne, hz⟩, report⟩
        · exact ⟨y, ⟨he, hy⟩, rfl⟩
      · exact image_mono (fun _ h => ⟨mem_univ _, h.2⟩))
    have impossible : x ∈ {y | y ≠ x} := same ▸ mem_univ x
    exact impossible rfl
  · intro isolate A B he
    ext x
    obtain ⟨U, hU, hx, only⟩ := isolate x
    have hit (S : Set X) : q x ∈ q '' (S ∩ U) ↔ x ∈ S := by
      constructor
      · rintro ⟨y, ⟨hy, hu⟩, report⟩
        exact only y hu report ▸ hy
      · exact fun hs => ⟨x, ⟨hs, hx⟩, rfl⟩
    rw [← hit A, ← hit B, he U hU]

/-- The table of all future reports realizes the equivalence exactly. -/
theorem futureEquivalent_iff_profile_eq (q : X → Y) (tests : Set (Set X)) (A B : Set X) :
    FutureEquivalent q tests A B ↔
      (fun U : tests => q '' (A ∩ U.val)) = (fun U : tests => q '' (B ∩ U.val)) := by
  constructor
  · exact fun h => funext fun U => h U.val U.property
  · exact fun h U hU => congrFun h ⟨U, hU⟩

/-- The unrestricted test recovers the present report. -/
theorem FutureEquivalent.report {q : X → Y} {tests : Set (Set X)} {A B : Set X}
    (h : FutureEquivalent q tests A B) (whole : univ ∈ tests) : q '' A = q '' B := by
  simpa only [inter_univ] using h univ whole

/-- Intersecting either record with the same allowed observation preserves
equivalence whenever the allowed tests are closed under binary intersection. -/
theorem FutureEquivalent.update {q : X → Y} {tests : Set (Set X)} {A B V : Set X}
    (h : FutureEquivalent q tests A B)
    (closed : ∀ U ∈ tests, ∀ W ∈ tests, U ∩ W ∈ tests) (hV : V ∈ tests) :
    FutureEquivalent q tests (A ∩ V) (B ∩ V) := by
  intro U hU
  simpa only [inter_assoc] using h (V ∩ U) (closed V hV U hU)

/-- A code admits an exact decoder for every allowed test if and only if
records given the same code are future-equivalent. This is a set-theoretic
factorization, with no computability assumption about the decoder. -/
theorem exact_decoder_iff {C : Type*} (q : X → Y) (tests : Set (Set X))
    (encode : Set X → C) :
    (∃ read : C → tests → Set Y, ∀ A (U : tests), read (encode A) U = q '' (A ∩ U.val)) ↔
      ∀ A B, encode A = encode B → FutureEquivalent q tests A B := by
  constructor
  · rintro ⟨read, correct⟩ A B same U hU
    calc
      _ = read (encode A) ⟨U, hU⟩ := (correct A _).symm
      _ = read (encode B) ⟨U, hU⟩ := by rw [same]
      _ = _ := correct B _
  · intro compatible
    refine ⟨fun c U => {y | ∃ B, encode B = c ∧ y ∈ q '' (B ∩ U.val)}, ?_⟩
    intro A U
    ext y
    constructor
    · rintro ⟨B, same, hit⟩
      rwa [← compatible B A same U.val U.property]
    · exact fun hit => ⟨A, rfl, hit⟩

private theorem observed_iff_fibre_hit (q : X → Y) (A U : Set X) (c : Y) :
    c ∈ q '' (A ∩ U) ↔ ((A ∩ q ⁻¹' {c}) ∩ U).Nonempty := by
  constructor
  · rintro ⟨x, ⟨hx, hu⟩, he⟩
    exact ⟨x, ⟨hx, he⟩, hu⟩
  · rintro ⟨x, ⟨hx, he⟩, hu⟩
    exact ⟨x, ⟨hx, hu⟩, he⟩

private theorem closure_eq_iff_open_hits [TopologicalSpace X] (s t : Set X) :
    closure s = closure t ↔ ∀ U, IsOpen U → ((s ∩ U).Nonempty ↔ (t ∩ U).Nonempty) := by
  constructor
  · intro h U hU
    calc
      _ ↔ (closure s ∩ U).Nonempty := (closure_inter_open_nonempty_iff hU).symm
      _ ↔ (closure t ∩ U).Nonempty := by rw [h]
      _ ↔ _ := closure_inter_open_nonempty_iff hU
  · intro h
    ext x
    simp only [mem_closure_iff]
    apply forall_congr'
    intro U
    apply forall_congr'
    intro hU
    apply forall_congr'
    intro _
    rw [inter_comm U s, inter_comm U t]
    exact h U hU

/-- When every open observation is allowed, the complete invariant consists
of the ambient closures of the record inside each report fibre. No continuity,
separation axiom or topology on the report type is needed. -/
theorem futureEquivalent_open_iff_fibre_closures [TopologicalSpace X]
    (q : X → Y) (A B : Set X) :
    FutureEquivalent q {U | IsOpen U} A B ↔
      ∀ c, closure (A ∩ q ⁻¹' {c}) = closure (B ∩ q ⁻¹' {c}) := by
  constructor
  · intro h c
    apply (closure_eq_iff_open_hits _ _).mpr
    intro U hU
    rw [← observed_iff_fibre_hit, ← observed_iff_fibre_hit, h U hU]
  · intro h U hU
    ext c
    rw [observed_iff_fibre_hit, observed_iff_fibre_hit]
    exact (closure_eq_iff_open_hits _ _).mp (h c) U hU

/-- Site columns in a binary calibration panel are distinct even up to complement. -/
def SeparatesSignedColumns {Row Site : Type*} (panel : Row → Site → Bool) : Prop :=
  ∀ i j b, (∀ r, (panel r i ^^ b) = panel r j) → i = j

/-- The same site permutation and the same site-specific inversions preserve each
indexed calibration row. -/
def PreservesCalibration {Row Site : Type*} (panel : Row → Site → Bool)
    (e : Equiv.Perm Site) (flip : Site → Bool) : Prop :=
  ∀ r i, (panel r i ^^ flip i) = panel r (e i)

/-- A panel with distinct columns up to complement pins every site. Any single
row then pins the inversion at every site. -/
theorem calibration_preserves_iff_identity {Row Site : Type*} [Nonempty Row]
    (panel : Row → Site → Bool) (separates : SeparatesSignedColumns panel)
    (e : Equiv.Perm Site) (flip : Site → Bool) :
    PreservesCalibration panel e flip ↔ e = Equiv.refl Site ∧ flip = fun _ => false := by
  constructor
  · intro preserves
    have fixed (i : Site) : i = e i :=
      separates i (e i) (flip i) (fun r => preserves r i)
    refine ⟨Equiv.ext (fun i => (fixed i).symm), ?_⟩
    obtain ⟨r⟩ := ‹Nonempty Row›
    funext i
    have same := preserves r i
    rw [← fixed i] at same
    apply (Bool.xor_right_inj (x := panel r i)).mp
    simpa using same
  · rintro ⟨rfl, rfl⟩ r i
    simp

/-- The column criterion is necessary as well. If two different columns agree
up to a fixed inversion, swapping those sites and applying that inversion at
both preserves every indexed row. -/
theorem calibration_rigid_iff_separates_signed_columns {Row Site : Type*} [Nonempty Row]
    (panel : Row → Site → Bool) :
    (∀ e flip, PreservesCalibration panel e flip →
      e = Equiv.refl Site ∧ flip = fun _ => false) ↔ SeparatesSignedColumns panel := by
  classical
  constructor
  · intro rigid i j b columns
    let flip (k : Site) := if k = i ∨ k = j then b else false
    have preserves : PreservesCalibration panel (Equiv.swap i j) flip := by
      intro r k
      by_cases hi : k = i
      · subst k
        simpa [flip] using columns r
      by_cases hj : k = j
      · subst k
        simp [flip, ← columns r]
      · simp [flip, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
    have fixed := congrArg (fun e : Equiv.Perm Site => e i) (rigid _ _ preserves).1
    simpa using fixed.symm
  · intro separates e flip
    exact (calibration_preserves_iff_identity panel separates e flip).mp

assert_kernel_only TetraStereo.Combinatorics.CommonRealization.calibration_preserves_iff_identity
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.calibration_rigid_iff_separates_signed_columns

/-- The indexed three-alkene table of the specified cyclododecatriene
projection has even E parity, with true representing E. -/
def TrieneWord (a b c : Bool) : Prop := (a ^^ b) = c

/-- Every pair of positions extends to a compatible word. -/
theorem triene_pair_extensions (a b : Bool) :
    (∃ c, TrieneWord a b c) ∧ (∃ c, TrieneWord a c b) ∧ (∃ c, TrieneWord c a b) := by
  refine ⟨⟨a ^^ b, rfl⟩, ⟨a ^^ b, ?_⟩, ⟨a ^^ b, ?_⟩⟩ <;> cases a <;> cases b <;> rfl

/-- No conjunction of constraints on pairs of the three original letters
defines the table. Relations may be arbitrary and may ignore an argument. -/
theorem triene_no_binary_conjunction :
    ¬ ∃ p₁₂ p₁₃ p₂₃ : Bool → Bool → Prop, ∀ a b c,
      TrieneWord a b c ↔ p₁₂ a b ∧ p₁₃ a c ∧ p₂₃ b c := by
  rintro ⟨p₁₂, p₁₃, p₂₃, h⟩
  obtain ⟨⟨c, hc⟩, ⟨b, hb⟩, ⟨a, ha⟩⟩ := triene_pair_extensions true true
  have odd := (h true true true).mpr
    ⟨((h _ _ _).mp hc).1, ((h _ _ _).mp hb).2.1, ((h _ _ _).mp ha).2.2⟩
  exact Bool.false_ne_true odd

/-- A record fixes one indexed bond at Z and lets the other two bonds
change together. False denotes Z throughout. -/
def TrieneFixedZ (d : Fin 3) (w : Fin 3 → Bool) : Prop :=
  w d = false ∧ ∀ i j, i ≠ d → j ≠ d → w i = w j

private theorem fixedZ_transport (e : Equiv.Perm (Fin 3)) (d : Fin 3) (w : Fin 3 → Bool) :
    TrieneFixedZ d (w ∘ e) ↔ TrieneFixedZ (e d) w := by
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨hz, ?_⟩
    intro i j
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    intro ha hb
    exact h a b (fun eq => ha (congrArg e eq)) (fun eq => hb (congrArg e eq))
  · rintro ⟨hz, h⟩
    exact ⟨hz, fun i j hi hj => h (e i) (e j) (fun eq => hi (e.injective eq))
      (fun eq => hj (e.injective eq))⟩

private theorem triene_has_fixedZ : ∀ w : Fin 3 → Bool,
    TrieneWord (w 0) (w 1) (w 2) ↔ ∃ i, TrieneFixedZ i w := by
  unfold TrieneWord TrieneFixedZ
  decide

/-- The union of the permitted relabellings of one relative pair and one
fixed Z is the entire even indexed table exactly when the fixed position
can be sent to all three indices. No group closure assumption is needed. -/
theorem triene_registration_exact_iff (allowed : Set (Equiv.Perm (Fin 3))) (d : Fin 3) :
    (∀ w : Fin 3 → Bool, (∃ e ∈ allowed, TrieneFixedZ d (w ∘ e)) ↔
      TrieneWord (w 0) (w 1) (w 2)) ↔ ∀ j, ∃ e ∈ allowed, e d = j := by
  constructor
  · intro exactTable j
    let probe (i : Fin 3) : Fin 3 → Bool := fun x => decide (x ≠ i)
    have onlyZ : ∀ i k, TrieneFixedZ k (probe i) ↔ k = i := by
      unfold TrieneFixedZ probe
      decide
    have even := (triene_has_fixedZ (probe j)).mpr ⟨j, (onlyZ j j).mpr rfl⟩
    obtain ⟨e, he, record⟩ := (exactTable (probe j)).mpr even
    exact ⟨e, he, (onlyZ j (e d)).mp ((fixedZ_transport e d _).mp record)⟩
  · intro reaches w
    constructor
    · rintro ⟨e, _, record⟩
      exact (triene_has_fixedZ w).mpr ⟨_, (fixedZ_transport e d w).mp record⟩
    · intro even
      obtain ⟨j, record⟩ := (triene_has_fixedZ w).mp even
      obtain ⟨e, he, rfl⟩ := reaches j
      exact ⟨e, he, (fixedZ_transport e d w).mpr record⟩

/-- The three cyclic rotations of the triene suffice, with no reflections. -/
theorem triene_rotations_exact (d : Fin 3) (w : Fin 3 → Bool) :
    (∃ shift : Fin 3, TrieneFixedZ d (w ∘ finCycle shift)) ↔
      TrieneWord (w 0) (w 1) (w 2) := by
  have reaches : ∀ a b : Fin 3, ∃ s : Fin 3, finCycle s a = b := by decide
  have all := (triene_registration_exact_iff (Set.range (finCycle (n := 3))) d).mpr
    (fun j => by obtain ⟨s, hs⟩ := reaches d j; exact ⟨_, ⟨s, rfl⟩, hs⟩) w
  simpa only [Set.exists_range_iff] using all

assert_kernel_only TetraStereo.Combinatorics.CommonRealization.triene_registration_exact_iff
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.triene_rotations_exact

assert_kernel_only TetraStereo.Combinatorics.CommonRealization.mem_joint_image_iff
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.joint_image_subset
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.joint_image_eq_iff
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.filter_identifiers_iff
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.identifier_update_exists_iff
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.joint_image_of_saturated
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.joint_image_of_saturated_nonempty
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.image_inter_forall_iff_injective
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.constant_report_strict
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.future_tests_separate_iff_fibre_isolation
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.decoded_test_image
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.decoded_range_eq_iff_test_reports
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.futureEquivalent_iff_profile_eq
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.FutureEquivalent.report
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.FutureEquivalent.update
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.exact_decoder_iff
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.futureEquivalent_open_iff_fibre_closures
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.triene_pair_extensions
assert_kernel_only TetraStereo.Combinatorics.CommonRealization.triene_no_binary_conjunction

end TetraStereo.Combinatorics.CommonRealization
