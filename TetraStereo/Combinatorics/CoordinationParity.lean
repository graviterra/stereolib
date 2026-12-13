import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TetraStereo.KernelOnly

/-! # Common branch exchanges at registered coordination sites

Each column has two branches. A single bit says whether they exchange at
*all* occurrences. Each row has its own ordered opposite pairs. Site and
axis identities, pinned pairs and the availability of branch exchanges
are hypotheses of the model. This file does not infer them from a graph.
-/

namespace TetraStereo.Combinatorics.CoordinationParity

/-- Exchanging the two ends of a fixed axis negates that coordinate. -/
def octahedron (a b c : Bool) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.diagonal ![if a then -1 else 1, if b then -1 else 1, if c then -1 else 1]

theorem orthogonal (a b c : Bool) :
    (octahedron a b c).transpose * octahedron a b c = 1 := by
  unfold octahedron
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;> rfl

/-- With each opposite pair fixed setwise, proper rotations exchange an
even number of pairs. -/
theorem proper_iff (a b c : Bool) :
    (octahedron a b c).det = 1 ↔ (a ^^ b ^^ c) = false := by
  rw [octahedron, Matrix.det_diagonal, Fin.prod_univ_three]
  cases a <;> cases b <;> cases c <;> decide

/-- In a trigonal bipyramid take (1,1,1) as the axial direction.
The three equatorial directions are permutations of (2,-1,-1).
Reflect in the equatorial plane if the two axial ports exchange. -/
def axial (a : Bool) : Matrix (Fin 3) (Fin 3) ℚ :=
  if a then Matrix.of fun i j => if i = j then 1 / 3 else -2 / 3 else 1

def equator (j i : Fin 3) : ℚ := if i = j then 2 else -1

/-- The output-to-input coordinate permutation `p` permutes the
equatorial directions by its inverse. -/
def bipyramid (p : Equiv.Perm (Fin 3)) (a : Bool) :=
  (axial a).submatrix p id

private theorem axial_action (a : Bool) :
    (axial a).transpose * axial a = 1 ∧
    ((axial a).mulVec (fun _ => 1) = fun _ => if a then -1 else 1) ∧
    ∀ j, (axial a).mulVec (equator j) = equator j := by
  cases a
  · simp [axial]
  · refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [axial, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
      all_goals simp +decide
      all_goals norm_num
    · funext i
      fin_cases i <;> norm_num [axial, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      all_goals simp +decide
      all_goals norm_num
    · intro j
      funext i
      fin_cases i <;> fin_cases j <;>
        norm_num [axial, Matrix.mulVec, dotProduct, Fin.sum_univ_three, equator]
      all_goals simp +decide
      all_goals norm_num

theorem bipyramid_action (p : Equiv.Perm (Fin 3)) (a : Bool) :
    (bipyramid p a).transpose * bipyramid p a = 1 ∧
    ((bipyramid p a).mulVec (fun _ => 1) = fun _ => if a then -1 else 1) ∧
    ∀ j, (bipyramid p a).mulVec (equator j) = equator (p.symm j) := by
  obtain ⟨orth, pole, ring⟩ := axial_action a
  unfold bipyramid
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, orth]
  · exact congrArg (fun v : Fin 3 → ℚ => v ∘ p) pole
  · intro j
    change ((axial a).mulVec (equator j)) ∘ p = _
    rw [ring]
    funext i
    simp [equator, Equiv.eq_symm_apply]

/-- A proper local map exchanges axial ports exactly when the
equatorial permutation is odd. -/
theorem bipyramid_proper_iff (p : Equiv.Perm (Fin 3)) (a : Bool) :
    (bipyramid p a).det = 1 ↔ (Equiv.Perm.sign p = -1 ↔ a = true) := by
  rw [bipyramid, Matrix.det_permute]
  have d : (axial a).det = if a then -1 else 1 := by
    cases a
    · simp [axial]
    · rw [Matrix.det_fin_three]
      norm_num [axial]
      simp +decide
      norm_num
  rw [d]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;>
    rw [h] <;> cases a <;> norm_num

variable {I J : Type*}

/-- XOR with one summand per occurrence. -/
def parity (v : I → Bool) : List I → Bool
  | [] => false
  | i :: is => v i ^^ parity v is

/-- `a` is the first pair or an incoming auxiliary pair. For each
nonterminal node, one opposite pair carries the new bit to the next
node. At the terminal node unused pairs are pinned. -/
def Chain (a : Bool) : List Bool → List Bool → Prop
  | [], w => w = [] ∧ (octahedron a false false).det = 1
  | [b], w => w = [] ∧ (octahedron a b false).det = 1
  | [b,c], w => w = [] ∧ (octahedron a b c).det = 1
  | _ :: _ :: _ :: _, [] => False
  | b :: c :: d :: bs, s :: ss =>
    (octahedron a b s).det = 1 ∧ Chain s (c :: d :: bs) ss

/-- Prefix parities on the internal links. -/
def links (a : Bool) : List Bool → List Bool
  | b :: c :: d :: bs => (a ^^ b) :: links (a ^^ b) (c :: d :: bs)
  | _ => []

private theorem links_length (a : Bool) (bs : List Bool) :
    (links a bs).length = bs.length - 2 := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    match bs with
    | [] | [_] => rfl
    | c :: d :: cs =>
      rw [links, List.length_cons, ih]
      simp only [List.length_cons]
      omega

/-- The simultaneous rotations force every internal bit. -/
theorem chain_iff (a : Bool) (bs w : List Bool) :
    Chain a bs w ↔ w = links a bs ∧ (a ^^ parity id bs) = false := by
  induction bs generalizing a w with
  | nil => simp [Chain, links, parity, proper_iff]
  | cons b bs ih =>
    match bs with
    | [] | [_] => simp [Chain, links, parity, proper_iff]
    | c :: d :: cs =>
      cases w with
      | nil => simp [Chain, links]
      | cons s ss =>
        have cancel : ∀ p q : Bool, (p ^^ q) = false ↔ q = p := by decide
        rw [Chain, proper_iff, cancel, ih, links, List.cons.injEq, and_assoc]
        exact and_congr_right fun h => by simp only [h, parity, id_eq, Bool.xor_assoc]

/-- Compress an arbitrary row to triples. A hand difference is placed
on the first pair at the first check. The empty row uses a pinned frame. -/
def Row (delta : Bool) : List Bool → List Bool → Prop
  | [], w => Chain delta [] w
  | a :: bs, w => Chain (delta ^^ a) bs w

def auxiliary (delta : Bool) : List Bool → List Bool
  | [] => []
  | a :: bs => links (delta ^^ a) bs

theorem auxiliary_length (delta : Bool) (bs : List Bool) :
    (auxiliary delta bs).length = bs.length - 3 := by
  cases bs with
  | nil => rfl
  | cons a bs => exact links_length _ _

theorem row_iff (delta : Bool) (bs : List Bool) (w : List Bool) :
    Row delta bs w ↔ w = auxiliary delta bs ∧ parity id bs = delta := by
  have cancel : ∀ p q : Bool, (p ^^ q) = false ↔ q = p := by decide
  cases bs <;> rw [Row, chain_iff] <;>
    simp only [parity, id_eq, Bool.xor_assoc, cancel, links, auxiliary]

/-- A single branch exchange pattern has to work throughout the record.
Each row has private auxiliary pairs. -/
def Network (rows : I → List J) (delta : I → Bool) (x : J → Bool) (w : I → List Bool) : Prop :=
  ∀ i, Row (delta i) ((rows i).map x) (w i)

private theorem network_spec (rows : I → List J) (delta : I → Bool) (x : J → Bool)
    (w : I → List Bool) :
    Network rows delta x w ↔
      w = (fun i => auxiliary (delta i) ((rows i).map x)) ∧
      ∀ i, parity x (rows i) = delta i := by
  have mapped (js : List J) : parity id (js.map x) = parity x js := by
    induction js <;> simp_all [parity]
  simp only [Network, row_iff, mapped, funext_iff, forall_and]

/-- In particular, setting all hand differences to false realizes
exactly the common kernel of an arbitrary family of finite checks. -/
theorem network_iff (rows : I → List J) (delta : I → Bool) (x : J → Bool) :
    (∃! w, Network rows delta x w) ↔ ∀ i, parity x (rows i) = delta i := by
  simp only [network_spec]
  constructor
  · rintro ⟨_, ⟨_, h⟩, _⟩
    exact h
  · intro h
    exact ⟨_, ⟨rfl, h⟩, fun _ hw => hw.1⟩

/-- Two patterns of row hands register under common branch exchanges
exactly when their XOR lies in the image of the check matrix. -/
theorem match_iff (rows : I → List J) (u v : I → Bool) :
    (∃ x w, Network rows (fun i => u i ^^ v i) x w) ↔
      ∃ x, ∀ i, parity x (rows i) = (u i ^^ v i) := by
  simp [network_spec]

private theorem xor_shuffle : ∀ a b c d : Bool,
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide

/-- If the given linear readings force a linear output, it is an XOR of
some sublist. When the tail does not suffice, subtract the head reading
and use one counterexample to eliminate it. -/
private theorem forced {X : Type*} (add : X → X → X) (read : I → X → Bool)
    (linear : ∀ i x y, read i (add x y) = (read i x ^^ read i y))
    (keep : List I) (f : X → Bool) (lin : ∀ x y, f (add x y) = (f x ^^ f y))
    (h : ∀ x, (∀ i ∈ keep, read i x = false) → f x = false) :
    ∃ w, w.Sublist keep ∧ ∀ x, parity (fun i => read i x) w = f x := by
  induction keep generalizing f with
  | nil => exact ⟨[], .refl _, fun x => (h x (by simp)).symm⟩
  | cons i is ih =>
    by_cases tail : ∀ x, (∀ j ∈ is, read j x = false) → f x = false
    · obtain ⟨w, sub, hw⟩ := ih f lin tail
      exact ⟨w, sub.cons i, hw⟩
    push_neg at tail
    obtain ⟨y, hy, fy⟩ := tail
    have head (x : X) (hx : ∀ j ∈ is, read j x = false) (hi : read i x = false) :
        f x = false := h x (by simpa [hi] using hx)
    have yi : read i y = true := by
      cases e : read i y
      · exact False.elim (fy (head y hy e))
      · rfl
    let g (x : X) := read i x ^^ f x
    have lin' (x y : X) : g (add x y) = (g x ^^ g y) := by
      unfold g
      rw [linear, lin]
      exact xor_shuffle _ _ _ _
    have zero (x : X) (hx : ∀ j ∈ is, read j x = false) : g x = false := by
      unfold g
      cases e : read i x with
      | false => rw [head x hx e]; rfl
      | true =>
        have eq := head (add x y) (fun j hj => by rw [linear, hx j hj, hy j hj]; rfl)
          (by rw [linear, e, yi]; rfl)
        rw [lin] at eq
        rw [Bool.eq_true_of_not_eq_false fy, Bool.xor_true] at eq
        simpa using eq
    obtain ⟨w, sub, hw⟩ := ih g lin' zero
    refine ⟨i :: w, sub.cons₂ i, fun x => ?_⟩
    rw [parity, hw]
    simp [g]

private theorem parity_xor (x y : J → Bool) (js : List J) :
    parity (fun j => x j ^^ y j) js = (parity x js ^^ parity y js) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [parity, ih, parity, parity]
    exact xor_shuffle _ _ _ _

private theorem parity_equal (v : I → Bool) (w : List I) (b : Bool)
    (h : ∀ i ∈ w, v i = b) :
    parity v w = (b && decide (w.length % 2 = 1)) := by
  induction w with
  | nil => simp [parity]
  | cons i is ih =>
    rw [parity, h i (by simp), ih (fun j hj => h j (by simp [hj])), List.length_cons]
    cases b
    · rfl
    · by_cases e : is.length % 2 = 1
      · simp [e, show (is.length + 1) % 2 ≠ 1 by omega]
      · simp [e, show (is.length + 1) % 2 = 1 by omega]

/-- Row dependence, stated as vanishing of the sum of the row
functionals on every branch exchange pattern. -/
def DependentRows (rows : I → List J) (w : List I) : Prop :=
  ∀ x : J → Bool, parity (fun i => parity x (rows i)) w = false

/-- Keep an arbitrary finite list of sites. A simultaneous match to the
mirror fails precisely when some odd sublist of retained equations
sums to zero. Each retained site contributes one reversed hand. If
a long row was split into several physical checks, use those checks
as separate rows here, with auxiliary columns included. -/
theorem mirror_obstruction_iff (rows : I → List J) (keep : List I) :
    (¬ ∃ x : J → Bool, ∀ i ∈ keep, parity x (rows i) = true) ↔
      ∃ w, w.Sublist keep ∧ w.length % 2 = 1 ∧ DependentRows rows w := by
  constructor
  · intro impossible
    let X := (J → Bool) × Bool
    let add (x y : X) : X := (fun j => x.1 j ^^ y.1 j, x.2 ^^ y.2)
    let read (i : I) (x : X) := parity x.1 (rows i) ^^ x.2
    have linear (i : I) (x y : X) : read i (add x y) = (read i x ^^ read i y) := by
      simp only [read, add, parity_xor]
      exact xor_shuffle _ _ _ _
    have pull (x : X) (h : ∀ i ∈ keep, read i x = false) : x.2 = false := by
      cases e : x.2 with
      | false => rfl
      | true => exact False.elim (impossible ⟨x.1, fun i hi => by simpa [read, e] using h i hi⟩)
    obtain ⟨w, sub, hw⟩ := forced add read linear keep Prod.snd (fun _ _ => rfl) pull
    refine ⟨w, sub, ?_, fun x => by simpa [read] using hw (x, false)⟩
    have odd := hw (fun _ => false, true)
    rw [parity_equal _ _ true (fun i _ => by
      simp [read, parity_equal (fun _ : J => false) (rows i) false (by simp)])] at odd
    simpa using odd
  · rintro ⟨w, sub, odd, dep⟩ ⟨x, hx⟩
    have h := dep x
    rw [parity_equal _ _ true (fun i hi => hx i (sub.subset hi))] at h
    simp [odd] at h

/-- The least number of retained sites ruling out a mirror match is
the least size of an odd zero sum. The equivalence for each bound also
covers instances with no obstruction. -/
theorem mirror_size_iff (rows : I → List J) (pool : List I) (k : ℕ) :
    (∃ keep : List I, keep.Sublist pool ∧ keep.length ≤ k ∧
      ¬ ∃ x : J → Bool, ∀ i ∈ keep, parity x (rows i) = true) ↔
    ∃ w, w.Sublist pool ∧ w.length ≤ k ∧ w.length % 2 = 1 ∧ DependentRows rows w := by
  constructor
  · rintro ⟨keep, sub, short, bad⟩
    obtain ⟨w, h, odd, dep⟩ := (mirror_obstruction_iff rows keep).mp bad
    exact ⟨w, h.trans sub, h.length_le.trans short, odd, dep⟩
  · rintro ⟨w, sub, short, odd, dep⟩
    exact ⟨w, sub, short, (mirror_obstruction_iff rows w).mpr ⟨w, .refl _, odd, dep⟩⟩

assert_kernel_only TetraStereo.Combinatorics.CoordinationParity.orthogonal
assert_kernel_only TetraStereo.Combinatorics.CoordinationParity.proper_iff
assert_kernel_only TetraStereo.Combinatorics.CoordinationParity.bipyramid_action
assert_kernel_only TetraStereo.Combinatorics.CoordinationParity.bipyramid_proper_iff
assert_kernel_only TetraStereo.Combinatorics.CoordinationParity.chain_iff
assert_kernel_only TetraStereo.Combinatorics.CoordinationParity.auxiliary_length
assert_kernel_only TetraStereo.Combinatorics.CoordinationParity.row_iff
assert_kernel_only TetraStereo.Combinatorics.CoordinationParity.network_iff
assert_kernel_only TetraStereo.Combinatorics.CoordinationParity.match_iff
assert_kernel_only TetraStereo.Combinatorics.CoordinationParity.mirror_obstruction_iff
assert_kernel_only TetraStereo.Combinatorics.CoordinationParity.mirror_size_iff

end TetraStereo.Combinatorics.CoordinationParity
