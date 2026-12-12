import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import TetraStereo.KernelOnly

/-! # A rigid cubane needs four isotope readings to distinguish its mirror

The three bits of an integer vertex encode its three Cartesian signs. A
rigid cube symmetry permutes the coordinate axes and independently changes
their signs. We compare four binary isotope layers under one permutation
of the eight sites. This is a result for a rigid, vertex-labelled cube.
-/

namespace TetraStereo.Combinatorics.RigidCubaneRegistration

/-- The output-to-input axis map, in lexicographic order. -/
def axis : Fin 6 → Fin 3 → Fin 3 :=
  ![![0,1,2], ![0,2,1], ![1,0,2], ![1,2,0], ![2,0,1], ![2,1,0]]

/-- The six rows are exactly the permutations of the three axes. -/
theorem axis_complete : ∀ q : Fin 3 → Fin 3,
    (∀ i j, q i = q j → i = j) ↔ ∃ p, ∀ i, q i = axis p i := by decide

/-- Apply an axis permutation and then change the signs in the flip mask. -/
def act (p : Fin 6) (f x : Fin 8) : Fin 8 :=
  let bit (i : Fin 3) := (x.val.testBit (axis p i).val).toNat
  ⟨((bit 0 + 2 * bit 1 + 4 * bit 2) ^^^ f.val) % 8, Nat.mod_lt _ (by decide)⟩

/-- The determinant sign is the product of the signs of the permutation
and of the three diagonal entries. -/
def proper (p : Fin 6) (f : Fin 8) : Bool :=
  let q := axis p
  let oddPermutation := decide (q 0 > q 1) ^^ decide (q 0 > q 2) ^^ decide (q 1 > q 2)
  !(oddPermutation ^^ f.val.testBit 0 ^^ f.val.testBit 1 ^^ f.val.testBit 2)

private def entry (p : Fin 6) (f : Fin 8) (i j : Fin 3) : ℤ :=
  if axis p i = j then (if f.val.testBit i.val then -1 else 1) else 0

/-- Direct determinant expansion of the signed 3-by-3 matrix independently
checks the orientation assigned to every code. -/
theorem determinant_check : ∀ (p : Fin 6) (f : Fin 8),
    let m := entry p f
    m 0 0 * (m 1 1 * m 2 2 - m 1 2 * m 2 1) -
    m 0 1 * (m 1 0 * m 2 2 - m 1 2 * m 2 0) +
    m 0 2 * (m 1 0 * m 2 1 - m 1 1 * m 2 0) = (if proper p f then 1 else -1) := by decide

private def codes := (List.finRange 6).flatMap (fun p => (List.finRange 8).map (p, ·))

theorem symmetry_counts :
    codes.countP (fun ⟨p,f⟩ => proper p f) = 24 ∧
    codes.countP (fun ⟨p,f⟩ => !(proper p f)) = 24 := by decide

/-- All 48 codes give distinct vertex maps, as already witnessed by their
action on the base vertex and its three neighbours. -/
theorem distinct_maps :
    (codes.map fun ⟨p,f⟩ => (act p f 0, act p f 1, act p f 2, act p f 4)).eraseDups.length = 48 := by
  decide

/-- Every code acts bijectively on the eight vertices. -/
theorem bijective_maps : ∀ (p : Fin 6) (f : Fin 8),
    (∀ x y : Fin 8, act p f x = act p f y → x = y) ∧
    (∀ y : Fin 8, ∃ x : Fin 8, act p f x = y) := by decide

/-- The four masks in the eight-site numbering. Bit x says that site x
carries the isotope indicated by that layer. -/
def mask : Fin 4 → ℕ := ![105, 129, 36, 24]

def central (x : Fin 8) : Fin 8 := ⟨(x.val ^^^ 7) % 8, Nat.mod_lt _ (by decide)⟩

def alignsLayer (p : Fin 6) (f : Fin 8) (i : Fin 4) : Prop :=
  ∀ x : Fin 8, (mask i).testBit x.val = (mask i).testBit (central (act p f x)).val

/-- A single proper rotation compares every retained isotope layer to its
centrally inverted copy. Bit i in keep retains layer i. -/
def mirrorMatch (keep : Fin 16) : Prop :=
  ∃ (p : Fin 6) (f : Fin 8), proper p f = true ∧
    ∀ i : Fin 4, keep.val.testBit i.val = true → alignsLayer p f i

/-- The four deletion witnesses, each given as (axis permutation, sign mask).
In layer order the rotations are the identity and three half-turns. -/
def deletionRotation : Fin 4 → Fin 6 × Fin 8 := ![(0,0), (1,1), (2,7), (5,7)]

theorem deletion_certificates : ∀ i : Fin 4,
    proper (deletionRotation i).1 (deletionRotation i).2 = true ∧
    ∀ j : Fin 4, alignsLayer (deletionRotation i).1 (deletionRotation i).2 j ↔ j ≠ i := by
  unfold alignsLayer
  decide

/-- Every proper subfamily registers onto the mirror and all four together
fail. This enumerates every signed axis permutation in the full-family test. -/
theorem mirror_match_iff_proper : ∀ keep : Fin 16, mirrorMatch keep ↔ keep ≠ 15 := by
  have no : ¬ mirrorMatch 15 := by unfold mirrorMatch alignsLayer; decide
  have missing : ∀ keep : Fin 16, keep ≠ 15 → ∃ i : Fin 4, keep.val.testBit i.val = false := by
    decide
  intro keep
  constructor
  · rintro h rfl
    exact no h
  · intro h
    obtain ⟨i, absent⟩ := missing keep h
    refine ⟨_, _, (deletion_certificates i).1, fun j hj => ?_⟩
    apply ((deletion_certificates i).2 j).mpr
    rintro rfl
    simp [absent] at hj

/-- Each diagonal is ordered from its even-Hamming-weight vertex to the
opposite odd-weight vertex, using even vertices 0, 3, 5, 6 in that order. -/
def endpoint (d : Fin 4) (odd : Bool) : Fin 8 :=
  let even := ![0,3,5,6] d
  if odd then central even else even

private def diagonal : Fin 8 → Fin 4 := ![0,3,2,1,1,2,3,0]

def diagonalAction (p : Fin 6) (f : Fin 8) (d : Fin 4) : Fin 4 :=
  diagonal (act p f (endpoint d false))

def exchangesEnds (f : Fin 8) : Bool := f.val.testBit 0 ^^ f.val.testBit 1 ^^ f.val.testBit 2

/-- Ordinary inversion parity on the four diagonal indices. -/
def oddDiagonal (q : Fin 4 → Fin 4) : Bool :=
  decide (q 0 > q 1) ^^ decide (q 0 > q 2) ^^ decide (q 0 > q 3) ^^
  decide (q 1 > q 2) ^^ decide (q 1 > q 3) ^^ decide (q 2 > q 3)

theorem endpoint_transport : ∀ p f d b,
    act p f (endpoint d b) = endpoint (diagonalAction p f d) (b ^^ exchangesEnds f) := by
  decide

private def tuple (q : Fin 4 → Fin 4) := (q 0, q 1, q 2, q 3)

private theorem tuple_injective {q r : Fin 4 → Fin 4} (h : tuple q = tuple r) : q = r := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ : q 0 = r 0 ∧ q 1 = r 1 ∧ q 2 = r 2 ∧ q 3 = r 3 := by
    simpa [tuple] using h
  funext i
  refine Fin.cases h₀ (Fin.cases h₁ (Fin.cases h₂ (Fin.cases h₃ (fun i => i.elim0)))) i

private def improperCodes := codes.filter (fun ⟨p,f⟩ => !(proper p f))

private def signatures := improperCodes.map
  (fun ⟨p,f⟩ => (tuple (diagonalAction p f), exchangesEnds f))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem signature_test : ∀ (q : Fin 4 → Fin 4) (s : Bool),
    (tuple q, s) ∈ signatures ↔
      (∀ i j, q i = q j → i = j) ∧ (oddDiagonal q ^^ s) = true := by decide

/-- Every improper signed cube symmetry induces either an odd permutation
of the four diagonals preserving the ends, or an even one reversing the
ends. Conversely each such signed diagonal action comes from the cube. -/
theorem improper_diagonal_iff (q : Fin 4 → Fin 4) (s : Bool) :
    (∃ (p : Fin 6) (f : Fin 8), proper p f = false ∧ diagonalAction p f = q ∧
      exchangesEnds f = s) ↔ Function.Injective q ∧ (oddDiagonal q ^^ s) = true := by
  have inCodes : ∀ (p : Fin 6) (f : Fin 8), (p,f) ∈ codes := by decide
  constructor
  · rintro ⟨p,f,h,rfl,rfl⟩
    have mem : (p,f) ∈ improperCodes := List.mem_filter.mpr ⟨inCodes p f, by simp [h]⟩
    obtain ⟨inj, orient⟩ := (signature_test _ _).mp (List.mem_map_of_mem mem)
    exact ⟨fun {i j} => inj i j, orient⟩
  · rintro ⟨inj, h⟩
    have mem := (signature_test q s).mpr ⟨fun _ _ hij => inj hij, h⟩
    obtain ⟨⟨p,f⟩, hpf, eq⟩ := List.mem_map.mp mem
    have neg : proper p f = false := by simpa using (List.mem_filter.mp hpf).2
    exact ⟨p, f, neg, tuple_injective (congrArg Prod.fst eq), congrArg Prod.snd eq⟩

/-- An improper symmetry may act on vertex labels by a prescribed map μ.
The same map is applied to the labels on all four ordered diagonals. -/
theorem transformed_colour_improper_iff {C : Type*} (μ : C → C) (colour : Fin 8 → C) :
    (∃ (p : Fin 6) (f : Fin 8), proper p f = false ∧ ∀ x, colour (act p f x) = μ (colour x)) ↔
    ∃ (q : Fin 4 → Fin 4) (s : Bool), Function.Injective q ∧
      (oddDiagonal q ^^ s) = true ∧
      ∀ d b, colour (endpoint (q d) (b ^^ s)) = μ (colour (endpoint d b)) := by
  constructor
  · rintro ⟨p,f,h,hc⟩
    obtain ⟨inj, sign⟩ := (improper_diagonal_iff _ _).mp ⟨p,f,h,rfl,rfl⟩
    exact ⟨_, _, inj, sign, fun d b => (endpoint_transport p f d b) ▸ hc (endpoint d b)⟩
  · rintro ⟨q,s,inj,sign,hc⟩
    obtain ⟨p,f,h,rfl,rfl⟩ := (improper_diagonal_iff q s).mpr ⟨inj,sign⟩
    refine ⟨p,f,h, fun x => ?_⟩
    have covers : ∀ x : Fin 8, ∃ d b, endpoint d b = x := by decide
    obtain ⟨d,b,rfl⟩ := covers x
    rw [endpoint_transport]
    exact hc d b

/-- For an arbitrary vertex-colour alphabet, mirror superposability means
one improper diagonal action preserves the ordered pairs of endpoint
colours, with the same choice of end reversal on every diagonal. -/
theorem arbitrary_colour_achirality_iff {C : Type*} (colour : Fin 8 → C) :
    (∃ (p : Fin 6) (f : Fin 8), proper p f = false ∧ ∀ x, colour (act p f x) = colour x) ↔
    ∃ (q : Fin 4 → Fin 4) (s : Bool), Function.Injective q ∧
      (oddDiagonal q ^^ s) = true ∧
      ∀ d b, colour (endpoint (q d) (b ^^ s)) = colour (endpoint d b) :=
  transformed_colour_improper_iff id colour

/-- Multiplying a signed axis map by central inversion toggles its
determinant and complements its sign mask. -/
theorem central_factor : ∀ p f, proper p (central f) = !(proper p f) ∧
    ∀ x, act p (central f) x = central (act p f x) := by decide

/-- Exact comparison to a centrally inverted decoration with a prescribed
label transform. An involutive μ can encode mirror-paired ligand labels. -/
theorem transformed_colour_mirror_iff {C : Type*} (μ : C → C) (colour : Fin 8 → C) :
    (∃ (p : Fin 6) (f : Fin 8), proper p f = true ∧
      ∀ x, colour (central (act p f x)) = μ (colour x)) ↔
    ∃ (q : Fin 4 → Fin 4) (s : Bool), Function.Injective q ∧
      (oddDiagonal q ^^ s) = true ∧
      ∀ d b, colour (endpoint (q d) (b ^^ s)) = μ (colour (endpoint d b)) := by
  rw [← transformed_colour_improper_iff]
  have cancel : ∀ x, central (central x) = x := by decide
  constructor
  · rintro ⟨p,f,h,hc⟩
    exact ⟨p, central f, by simp [(central_factor p f).1, h],
      fun x => by rw [(central_factor p f).2 x]; exact hc x⟩
  · rintro ⟨p,f,h,hc⟩
    exact ⟨p, central f, by simp [(central_factor p f).1, h],
      fun x => by rw [(central_factor p f).2 x, cancel]; exact hc x⟩

/-- The same colour criterion expressed using a proper rotation onto the
centrally inverted decoration, as in the four-isotope witness. -/
theorem arbitrary_colour_mirror_iff {C : Type*} (colour : Fin 8 → C) :
    (∃ (p : Fin 6) (f : Fin 8), proper p f = true ∧
      ∀ x, colour (central (act p f x)) = colour x) ↔
    ∃ (q : Fin 4 → Fin 4) (s : Bool), Function.Injective q ∧
      (oddDiagonal q ^^ s) = true ∧
      ∀ d b, colour (endpoint (q d) (b ^^ s)) = colour (endpoint d b) :=
  transformed_colour_mirror_iff id colour

assert_kernel_only TetraStereo.Combinatorics.RigidCubaneRegistration.transformed_colour_improper_iff
assert_kernel_only TetraStereo.Combinatorics.RigidCubaneRegistration.transformed_colour_mirror_iff
assert_kernel_only TetraStereo.Combinatorics.RigidCubaneRegistration.central_factor
assert_kernel_only TetraStereo.Combinatorics.RigidCubaneRegistration.arbitrary_colour_mirror_iff

assert_kernel_only TetraStereo.Combinatorics.RigidCubaneRegistration.endpoint_transport
assert_kernel_only TetraStereo.Combinatorics.RigidCubaneRegistration.improper_diagonal_iff
assert_kernel_only TetraStereo.Combinatorics.RigidCubaneRegistration.arbitrary_colour_achirality_iff

assert_kernel_only TetraStereo.Combinatorics.RigidCubaneRegistration.axis_complete
assert_kernel_only TetraStereo.Combinatorics.RigidCubaneRegistration.determinant_check
assert_kernel_only TetraStereo.Combinatorics.RigidCubaneRegistration.symmetry_counts
assert_kernel_only TetraStereo.Combinatorics.RigidCubaneRegistration.distinct_maps
assert_kernel_only TetraStereo.Combinatorics.RigidCubaneRegistration.bijective_maps
assert_kernel_only TetraStereo.Combinatorics.RigidCubaneRegistration.deletion_certificates
assert_kernel_only TetraStereo.Combinatorics.RigidCubaneRegistration.mirror_match_iff_proper

end TetraStereo.Combinatorics.RigidCubaneRegistration

namespace TetraStereo.Combinatorics.MirrorActions

variable {P : Type*}

/-- On any state space, joint fixation by the spatial and physical mirrors
is equivalent to joint fixation by the spatial and local mirrors. Only
injectivity of the spatial operation is needed for this equivalence. -/
theorem both_fixed_iff (S L : P → P) (hS : Function.Injective S) (p : P) :
    (S p = p ∧ S (L p) = p) ↔ (S p = p ∧ L p = p) := by
  constructor
  · rintro ⟨sp, slp⟩
    exact ⟨sp, hS (slp.trans sp.symm)⟩
  · rintro ⟨sp, lp⟩
    exact ⟨sp, (congrArg S lp).trans sp⟩

/-- If the local mirror fixes this state, the spatial and physical tests
give the same result for it. -/
theorem agree_of_local_fixed (S L : P → P) (p : P) (h : L p = p) :
    S p = p ↔ S (L p) = p := by rw [h]

/-- The number of different states obtained by taking neither operation,
either one individually, or their composition. -/
noncomputable def imageCount (S L : P → P) (p : P) : ℕ := by
  classical exact ({p, S p, L p, S (L p)} : Finset P).card

open Classical in
/-- Two commuting involutions give one, two, or four distinct images, with
the orbit size determined exactly by which of S, L, and S∘L fix p. -/
theorem image_count (S L : P → P) (hS : Function.Involutive S)
    (hL : Function.Involutive L) (comm : Function.Commute S L) (p : P) :
    imageCount S L p = if S p = p ∧ L p = p then 1
      else if S p = p ∨ L p = p ∨ S (L p) = p then 2 else 4 := by
  classical
  by_cases sp : S p = p
  · by_cases lp : L p = p
    · simp [imageCount, sp, lp]
    · have slp := (comm p).trans (congrArg L sp)
      simp [imageCount, sp, lp, slp, Finset.card_pair (Ne.symm lp)]
  · by_cases lp : L p = p
    · simp [imageCount, sp, lp, Finset.card_pair (Ne.symm sp)]
    · by_cases slp : S (L p) = p
      · have same : L p = S p := (hS (L p)).symm.trans (congrArg S slp)
        simp [imageCount, sp, same, hS p]
      · have different : S p ≠ L p := fun h => slp ((congrArg S h.symm).trans (hS p))
        have sc : S p ≠ S (L p) := fun h => lp (hS.injective h).symm
        have lc : L p ≠ S (L p) := fun h => sp (hL.injective (h.trans (comm p))).symm
        simp [imageCount, sp, lp, slp, Ne.symm sp, Ne.symm lp, Ne.symm slp, different, sc, lc]

/-- A relabelling which applies a label involution at every step forces
that involution to fix the label at each site with an odd return time. -/
theorem fixed_label_of_odd_return {V C : Type*} (w : V → C) (h : V → V) (μ : C → C)
    (mirror : Function.Involutive μ) (equivariant : Function.Semiconj w h μ)
    (v : V) {k : ℕ} (odd : Odd k) (returns : h^[k] v = v) : μ (w v) = w v := by
  simpa only [returns, mirror.iterate_odd odd] using (equivariant.iterate_right k v).symm

/-- Given a label-preserving witness and a label-mirroring witness, their
relative permutation applies the label involution. If each site returns
after an odd number of relative steps, every occupied label is mirror-fixed. -/
theorem simultaneous_witnesses_force_fixed_labels {V C : Type*} (w : V → C) (μ : C → C)
    (mirror : Function.Involutive μ) (ordinary transformed : Equiv.Perm V)
    (scalar : ∀ x, w (ordinary x) = w x) (physical : ∀ x, w (transformed x) = μ (w x))
    (returns : ∀ v, ∃ k : ℕ, Odd k ∧ (transformed ∘ ordinary.symm)^[k] v = v) :
    ∀ v, μ (w v) = w v := by
  have relative : Function.Semiconj w (transformed ∘ ordinary.symm) μ := by
    intro v
    change w (transformed (ordinary.symm v)) = μ (w v)
    rw [physical, ← scalar (ordinary.symm v), ordinary.apply_symm_apply]
  intro v
  obtain ⟨k, odd, back⟩ := returns v
  exact fixed_label_of_odd_return w _ μ mirror relative v odd back

assert_kernel_only TetraStereo.Combinatorics.MirrorActions.fixed_label_of_odd_return
assert_kernel_only TetraStereo.Combinatorics.MirrorActions.simultaneous_witnesses_force_fixed_labels

assert_kernel_only TetraStereo.Combinatorics.MirrorActions.both_fixed_iff
assert_kernel_only TetraStereo.Combinatorics.MirrorActions.agree_of_local_fixed
assert_kernel_only TetraStereo.Combinatorics.MirrorActions.image_count

end TetraStereo.Combinatorics.MirrorActions
