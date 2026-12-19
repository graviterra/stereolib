import TetraStereo.Combinatorics.UniversalRingReconstructionObstruction

/-!
# Indistinguishability of equivariant single-site experiments

The same site-indexed input rule must transform equivariantly under
both candidate markings. For transitive actions the orbit is its full
range. For regular actions the multiplicities agree as well, even if
the input rule is not injective.

The parameter type may be infinite. Within a block every parameter is
observed at the same site with the same hidden relabeling. The result
does not apply to observations of two different sites registered under
one common permutation, or to rules that depend on the unknown marking.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Obstruction
open Universal.Choice.Orbit Universal.Choice.Orbit.Fingerprint Equiv Set
noncomputable section

section General
variable {J : Type} {X M : Type*} {m : Marking J}

/-- The parameter, if any, stays fixed when the input site moves. -/
def Unary (m : Marking J) (q : J → Table J) :=
  ∀ g, Allowed m g → ∀ i, relabel g (q i) = q (g.symm i)

theorem unary_range (moves : ∀ i j, ∃ g, Allowed m g ∧ g i = j)
    {q : J → Table J} (h : Unary m q) (a : J) : orbit m (q a) = Set.range q := by
  ext D
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨_,(h g hg a).symm⟩
  rintro ⟨i,rfl⟩
  obtain ⟨g,hg,e⟩ := moves i a
  exact ⟨g,hg,by rw [h g hg, ← e, Equiv.symm_apply_apply]⟩

theorem regular_product [Fintype J] [DecidableEq J] [CommMonoid M]
    (moves : ∀ i j, ∃ g, Allowed m g ∧ g i = j)
    (unique : ∀ {g k}, Allowed m g → Allowed m k → ∀ i, g i = k i → g = k)
    (q : J → X) (rename : Perm J → X → X)
    (h : ∀ g, Allowed m g → ∀ i, rename g (q i) = q (g.symm i))
    (a : J) (weight : X → M) :
    (∏ g ∈ Probes.perms m, weight (rename g (q a))) = ∏ i, weight (q i) := by
  have mem (g : Perm J) : g ∈ Probes.perms m ↔ Allowed m g := by simp [Probes.perms]
  refine Finset.prod_bij (fun g _ => g.symm a) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro g ag k ak e
    simpa using congrArg Equiv.symm (unique ((mem g).mp ag).symm ((mem k).mp ak).symm a e)
  · intro i _
    obtain ⟨g,hg,e⟩ := moves i a
    exact ⟨g,(mem g).mpr hg, by simp [← e]⟩
  · exact fun g hg => congrArg weight (h g ((mem g).mp hg) a)

end General

theorem unary_orbit {b : Bool} {q : I → Table I} (h : Unary (mark b) q) (a : I) :
    orbit (mark b) (q a) = Set.range q := unary_range (transitive b) h a

theorem unary_product {M : Type*} [CommMonoid M] {b : Bool} {q : I → Table I}
    (h : Unary (mark b) q) (a : I) (weight : Table I → M) :
    (∏ g ∈ Probes.perms (mark b), weight (relabel g (q a))) = ∏ i, weight (q i) :=
  regular_product (transitive b) free q relabel h a weight

theorem unary_polynomial {q : I → Table I} (h : ∀ b, Unary (mark b) q) (a : I) (s t : ℝ) :
    probe (Probes.rows (mark true) (q a)) s t =
      probe (Probes.rows (mark false) (q a)) s t := by
  let weight := fun F : Table I => s - (code (Probes.row F)).eval t
  simp only [probe, Probes.rows, List.map_map, Finset.prod_map_toList, Function.comp_def]
  exact (unary_product (h true) a weight).trans (unary_product (h false) a weight).symm

variable {P : Type*} (q : P → I → Table I)

/-- A single hidden permutation reindexes every parameter at site a. -/
def blockOrbit (b : Bool) (a : I) : Set (P → Table I) :=
  {x | ∃ g, Allowed (mark b) g ∧ ∀ p, relabel g (q p a) = x p}

theorem block_range {b : Bool} (h : ∀ p, Unary (mark b) (q p)) (a : I) :
    blockOrbit q b a = Set.range (fun i p => q p i) := by
  ext x
  constructor
  · rintro ⟨g,hg,e⟩
    exact ⟨g.symm a,funext fun p => (h p g hg a).symm.trans (e p)⟩
  rintro ⟨i,rfl⟩
  obtain ⟨g,hg,e⟩ := transitive b i a
  exact ⟨g,hg,fun p => by rw [h p g hg, ← e, Equiv.symm_apply_apply]⟩

theorem block_product {M : Type*} [CommMonoid M] {b : Bool}
    (h : ∀ p, Unary (mark b) (q p)) (a : I) (weight : (P → Table I) → M) :
    (∏ g ∈ Probes.perms (mark b), weight (fun p => relabel g (q p a))) =
      ∏ i : I, weight (fun p => q p i) :=
  regular_product (transitive b) free (fun i p => q p i) (fun g x p => relabel g (x p))
    (fun g hg i => funext fun p => h p g hg i) a weight

abbrev UnaryData (P : Type*) := I →
  (P → Set (Table I)) × (P → ℝ → ℝ → ℝ) × Set (P → Table I) × (((P → Table I) → ℝ) → ℝ)

/-- Complete single-site orbits and real probes, with joint same-site
blocks and arbitrary real product tests on those blocks. -/
def transcript (b : Bool) : UnaryData P := fun a : I =>
  ((fun p => orbit (mark b) (q p a)),
   (fun p => probe (Probes.rows (mark b) (q p a))),
   blockOrbit q b a,
   fun weight : (P → Table I) → ℝ =>
     ∏ g ∈ Probes.perms (mark b), weight (fun p => relabel g (q p a)))

theorem unary_indistinguishable (h : ∀ p b, Unary (mark b) (q p)) :
    transcript q true = transcript q false := by
  funext a
  unfold transcript
  refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) (Prod.ext ?_ ?_))
  · exact (unary_orbit (h p true) a).trans (unary_orbit (h p false) a).symm
  · exact funext fun s => funext fun t => unary_polynomial (h p) a s t
  · exact (block_range q (fun p => h p true) a).trans (block_range q (fun p => h p false) a).symm
  · exact funext fun w => (block_product q (fun p => h p true) a w).trans
      (block_product q (fun p => h p false) a w).symm

theorem unary_impossible (h : ∀ p b, Unary (mark b) (q p)) :
    ¬ ∃ decode : UnaryData P → Bool, ∀ b : Bool, decode (transcript q b) = b := by
  rintro ⟨decode,correct⟩
  have e := congrArg decode (unary_indistinguishable q h)
  rw [correct,correct] at e
  contradiction

assert_kernel_only unary_range
assert_kernel_only regular_product
assert_kernel_only unary_orbit
assert_kernel_only unary_product
assert_kernel_only unary_polynomial
assert_kernel_only block_range
assert_kernel_only block_product
assert_kernel_only unary_indistinguishable
assert_kernel_only unary_impossible

end
end TetraStereo.Combinatorics.RingBoundary.Obstruction
