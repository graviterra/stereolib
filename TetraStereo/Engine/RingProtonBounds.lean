import TetraStereo.Engine.RingProtonContacts
import TetraStereo.Engine.RingDiolContacts

/-!
# Two sufficient three-angstrom proton bounds on the deposited diol

Each query asserts that a static H–H separation is at most 3 Å. Both C–H
lengths are supplied. The other coordinates are held fixed. The two bounds
to the vinylic hydrogens H5A and H6A together force both ligand readings,
even with only upper bounds on the two C–H lengths. We classify pairs
of true proximity statements. No conclusion about averaged signals is used.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingProtonBounds

open OneCenter RingDiolCrystal RingDiolRelative RingOrientationTransfer
open RingDiolContacts RingDiolTargets
open TetraStereo.Combinatorics.HexagonStrip (V det)

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem atom18 : ref 18 = v3 3748276800 12919506600 3437858080 := by
  have e := coords 18 3748276800 12919506600 3437858080 (by decide +kernel)
  norm_num at e
  exact e

theorem atom19 : ref 19 = v3 3553977600 11542802600 1074330650 := by
  have e := coords 19 3553977600 11542802600 1074330650 (by decide +kernel)
  norm_num at e
  exact e

/-- Squared slack weights 1.1 × 10⁹ and 0.9 × 10⁹ in the integer length unit. -/
theorem first_bound (x : V) (bond : ‖x - ref 0‖ ≤ ‖ref 12 - ref 0‖)
    (hit : ‖x - ref 18‖ ≤ 3000000000) :
    det (ref 8 - x) (ref 1 - x) (ref 7 - x) < 0 := by
  have hb := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr bond
  have hc := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3000000000)).mpr hit
  rw [mag, mag, atom0, atom12] at hb
  rw [mag, atom18] at hc
  rw [atom8, atom1, atom7]
  have cert := add_nonneg (add_nonneg
    (sq_nonneg (4000000000 * x 0 - 22113434918492023210))
    (sq_nonneg (4000000000 * x 1 - 52716509760217587360)))
    (sq_nonneg (4000000000 * x 2 - 4425638929181968800))
  simp [det, v3] at hb hc ⊢
  ring_nf at hb hc cert ⊢
  linarith only [hb, hc, cert]

/-- Squared slack weights 1.3 × 10⁹ and 0.9 × 10⁹. -/
theorem second_bound (y : V) (bond : ‖y - ref 1‖ ≤ ‖ref 13 - ref 1‖)
    (hit : ‖y - ref 19‖ ≤ 3000000000) :
    det (ref 9 - y) (ref 0 - y) (ref 2 - y) < 0 := by
  have hb := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr bond
  have hc := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3000000000)).mpr hit
  rw [mag, mag, atom1, atom13] at hb
  rw [mag, atom19] at hc
  rw [atom9, atom0, atom2]
  have cert := add_nonneg (add_nonneg
    (sq_nonneg (4400000000 * y 0 - 21815260820972936030))
    (sq_nonneg (4400000000 * y 1 - 61957301646157165360)))
    (sq_nonneg (4400000000 * y 2 - 6819688158649382400))
  simp [det, v3] at hb hc ⊢
  ring_nf at hb hc cert ⊢
  linarith only [hb, hc, cert]

def near (i j : Idx) := decide (d2 original i j ≤ (3000000000 : ℚ)^2)

theorem near_iff (i j : Idx) : near i j = true ↔ ‖ref i - ref j‖ ≤ 3000000000 := by
  rw [near, decide_eq_true_eq,
    ← sq_le_sq₀ (norm_nonneg (ref i - ref j)) (by norm_num : (0 : ℝ) ≤ 3000000000)]
  change _ ↔ ‖placed original i - placed original j‖ ^ 2 ≤ _
  rw [← d2_cast]
  norm_cast

def leftSet := RingProtonContacts.targets.filter (near 12)
def rightSet := RingProtonContacts.targets.filter (near 13)

theorem active :
    leftSet = [10,15,18,21,22,23] ∧ rightSet = [11,14,15,17,19,23] ∧
    near 12 13 = true := by
  decide +kernel

/-- For the failing targets a half-turn about another fixed axis can meet
the bound while reversing the sign. The axis need not pass through the target. -/
private def Check (c t axis : Idx) (q : Q Idx) : Prop :=
  let h := q.1
  let s := trial c h axis
  d2 s h c = d2 original h c ∧ d2 s h t ≤ (3000000000 : ℚ)^2 ∧ 0 < qvol s q ∧
    pts s c = pts original c ∧ pts s t = pts original t ∧
    pts s q.2.1 = pts original q.2.1 ∧ pts s q.2.2.1 = pts original q.2.2.1 ∧
    pts s q.2.2.2 = pts original q.2.2.2 ∧ s.positions.Nodup

private instance (c t axis : Idx) (q : Q Idx) : Decidable (Check c t axis q) := by
  unfold Check
  dsimp only
  infer_instance

def Wrong (c t : Idx) (q : Q Idx) : Prop :=
  ∃ x : V, ‖x - ref c‖ = ‖ref q.1 - ref c‖ ∧ ‖x - ref t‖ ≤ 3000000000 ∧
    0 < det (ref q.2.1 - x) (ref q.2.2.1 - x) (ref q.2.2.2 - x)

private theorem wrong_of_check {c t axis : Idx} {q : Q Idx} (h : Check c t axis q) :
    Wrong c t q := by
  let s := trial c q.1 axis
  obtain ⟨hc,ht,hv,e1,e2,e3,e4,e5,_⟩ := h
  have fix (i : Idx) (e : pts s i = pts original i) : placed s i = ref i := by
    ext j
    change (RingAlkenePlanarity.scalar (pts s) (i,j) : ℝ) =
      ↑(RingAlkenePlanarity.scalar (pts original) (i,j))
    simp only [RingAlkenePlanarity.scalar, e]
  refine ⟨placed s q.1, ?_, ?_, ?_⟩
  · have eq : (d2 s q.1 c : ℝ) = ↑(d2 original q.1 c) := by exact_mod_cast hc
    rw [d2_cast, d2_cast, fix c e1] at eq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq
  · have le : (d2 s q.1 t : ℝ) ≤ (3000000000 : ℝ)^2 := by exact_mod_cast ht
    rw [d2_cast, fix t e2] at le
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3000000000)).mp le
  · have v : 0 < vol (placed s) q := by
      rw [← qvol_cast]
      exact_mod_cast hv
    rw [vol, fix _ e3, fix _ e4, fix _ e5] at v
    exact v

theorem first_wrong (t : Idx) (ht : t ∈ leftSet) (miss : t ≠ 18) : Wrong 0 t first := by
  have all : ∀ i : Idx, i ∈ leftSet → i ≠ 18 →
      Check 0 i (if i = 21 then 9 else 2) first := by decide +kernel
  exact wrong_of_check (all t ht miss)

theorem second_wrong (t : Idx) (ht : t ∈ rightSet) (miss : t ≠ 19) : Wrong 1 t second := by
  have all : ∀ i : Idx, i ∈ rightSet → i ≠ 19 → Check 1 i 5 second := by decide +kernel
  exact wrong_of_check (all t ht miss)

inductive Probe where
  | atA (i : Idx)
  | atB (i : Idx)
  | betweenH
  deriving DecidableEq

open Probe

def queries := (leftSet.map atA ++ rightSet.map atB) ++ [betweenH]

def Hit (x y : V) : Probe → Prop
  | atA i => ‖x - ref i‖ ≤ 3000000000
  | atB i => ‖y - ref i‖ ≤ 3000000000
  | betweenH => ‖x - y‖ ≤ 3000000000

theorem true_at_ref {a : Probe} (h : a ∈ queries) : Hit (ref 12) (ref 13) a := by
  simp only [queries, List.mem_append, List.mem_map, List.mem_singleton] at h
  rcases h with ((⟨i,hi,rfl⟩ | ⟨j,hj,rfl⟩) | rfl)
  · exact (near_iff 12 i).mp (List.mem_filter.mp hi).2
  · exact (near_iff 13 j).mp (List.mem_filter.mp hj).2
  · exact (near_iff 12 13).mp active.2.2

def Solves (a b : Probe) : Prop :=
  ∀ x y : V, ‖x - ref 0‖ = ‖ref 12 - ref 0‖ → ‖y - ref 1‖ = ‖ref 13 - ref 1‖ →
    Hit x y a → Hit x y b →
    det (ref 8 - x) (ref 1 - x) (ref 7 - x) < 0 ∧
    det (ref 9 - y) (ref 0 - y) (ref 2 - y) < 0

theorem swap {a b : Probe} (h : Solves a b) : Solves b a :=
  fun x y u v s t => h x y u v t s

theorem sufficient : Solves (atA 18) (atB 19) :=
  fun x y hx hy a b => ⟨first_bound x hx.le a, second_bound y hy.le b⟩

theorem needs_A {a b : Probe} (ha : a ∈ queries) (hb : b ∈ queries) (h : Solves a b) :
    (∃ i, a = atA i) ∨ (∃ j, b = atA j) := by
  obtain ⟨x,hx,hh,pos⟩ := first_fails 13 (Or.inr rfl) (by decide)
  have hit (c : Probe) (hc : c ∈ queries) (miss : ¬∃ i, c = atA i) : Hit x (ref 13) c := by
    cases c with
    | atA i => exact (miss ⟨i,rfl⟩).elim
    | atB _ => exact true_at_ref hc
    | betweenH =>
      change ‖x - ref 13‖ ≤ 3000000000
      exact hh.le.trans ((near_iff 12 13).mp active.2.2)
  by_contra bad
  exact lt_asymm pos (h x (ref 13) hx rfl (hit a ha (fun e => bad (.inl e)))
    (hit b hb (fun e => bad (.inr e)))).1

theorem needs_B {a b : Probe} (ha : a ∈ queries) (hb : b ∈ queries) (h : Solves a b) :
    (∃ i, a = atB i) ∨ (∃ j, b = atB j) := by
  obtain ⟨y,hy,hh,pos⟩ := second_fails 12 (Or.inr rfl) (by decide)
  have hit (c : Probe) (hc : c ∈ queries) (miss : ¬∃ i, c = atB i) : Hit (ref 12) y c := by
    cases c with
    | atB i => exact (miss ⟨i,rfl⟩).elim
    | atA _ => exact true_at_ref hc
    | betweenH =>
      change ‖ref 12 - y‖ ≤ 3000000000
      rw [norm_sub_rev]
      have e := (near_iff 12 13).mp active.2.2
      rw [norm_sub_rev] at e
      exact hh.le.trans e
  by_contra bad
  exact lt_asymm pos (h (ref 12) y rfl hy (hit a ha (fun e => bad (.inl e)))
    (hit b hb (fun e => bad (.inr e)))).2

theorem target_ids {i j : Idx} (ha : atA i ∈ queries) (hb : atB j ∈ queries)
    (h : Solves (atA i) (atB j)) : i = 18 ∧ j = 19 := by
  have la : ∀ t : Idx, atA t ∈ queries → t ∈ leftSet := by decide +kernel
  have lb : ∀ t : Idx, atB t ∈ queries → t ∈ rightSet := by decide +kernel
  constructor
  · by_contra miss
    obtain ⟨x,hx,hi,pos⟩ := first_wrong i (la i ha) miss
    exact lt_asymm pos (h x (ref 13) hx rfl hi (true_at_ref hb)).1
  · by_contra miss
    obtain ⟨y,hy,hj,pos⟩ := second_wrong j (lb j hb) miss
    exact lt_asymm pos (h (ref 12) y rfl hy (true_at_ref ha) hj).2

theorem unique_pair {a b : Probe} (ha : a ∈ queries) (hb : b ∈ queries) :
    Solves a b ↔ (a = atA 18 ∧ b = atB 19) ∨ (a = atB 19 ∧ b = atA 18) := by
  constructor
  · intro h
    have req := needs_B ha hb h
    rcases needs_A ha hb h with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rcases req with ⟨j,e⟩ | ⟨j,rfl⟩
      · cases e
      obtain ⟨rfl,rfl⟩ := target_ids ha hb h
      exact Or.inl ⟨rfl,rfl⟩
    · rcases req with ⟨j,rfl⟩ | ⟨j,e⟩
      · obtain ⟨rfl,rfl⟩ := target_ids hb ha (swap h)
        exact Or.inr ⟨rfl,rfl⟩
      cases e
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact sufficient
  · exact swap sufficient

def pairs : List Probe → List (Probe × Probe)
  | [] => []
  | i :: rest => rest.map (fun j => (i,j)) ++ pairs rest

def wins (p : Probe × Probe) : Bool :=
  decide ((p.1 = atA 18 ∧ p.2 = atB 19) ∨ (p.1 = atB 19 ∧ p.2 = atA 18))

theorem correct {a b : Probe} (ha : a ∈ queries) (hb : b ∈ queries) :
    wins (a,b) = true ↔ Solves a b :=
  decide_eq_true_iff.trans (unique_pair ha hb).symm

theorem count :
    queries.Nodup ∧ queries.length = 13 ∧ (pairs queries).length = 78 ∧
    (pairs queries).filter wins = [(atA 18, atB 19)] := by
  decide +kernel

/-- Only the oriented heavy sites and the two fixed vinylic H sites are used. -/
theorem readback (s : SpatialConfiguration) (n : s.positions.length = 24)
    (heavy : ∀ i : Idx, i.val < 10 → placed s i = ref i)
    (ba : ‖placed s 12 - ref 0‖ ≤ ‖ref 12 - ref 0‖)
    (bb : ‖placed s 13 - ref 1‖ ≤ ‖ref 13 - ref 1‖)
    (a : ‖placed s 12 - ref 18‖ ≤ 3000000000)
    (b : ‖placed s 13 - ref 19‖ ≤ 3000000000) :
    hands s = (some .R, some .R) := by
  have t : 0 < vol (placed s) twist := by
    unfold vol twist
    simp only [heavy 4 (by decide), heavy 5 (by decide), heavy 3 (by decide), heavy 6 (by decide)]
    exact signs.2.2.1
  have x : vol (placed s) first < 0 := by
    unfold vol first
    simp only [heavy 8 (by decide), heavy 1 (by decide), heavy 7 (by decide)]
    exact first_bound _ ba a
  have y : vol (placed s) second < 0 := by
    unfold vol second
    simp only [heavy 9 (by decide), heavy 0 (by decide), heavy 2 (by decide)]
    exact second_bound _ bb b
  rw [decode_hands s n (mul_neg_of_neg_of_pos x t) (mul_neg_of_neg_of_pos y t)]
  rw [← qvol_cast] at t
  have bit : 0 < qvol s twist := by exact_mod_cast t
  simp [twistBit, bit]

assert_kernel_only atom18
assert_kernel_only atom19
assert_kernel_only first_bound
assert_kernel_only second_bound
assert_kernel_only near_iff
assert_kernel_only active
assert_kernel_only first_wrong
assert_kernel_only second_wrong
assert_kernel_only true_at_ref
assert_kernel_only swap
assert_kernel_only sufficient
assert_kernel_only needs_A
assert_kernel_only needs_B
assert_kernel_only target_ids
assert_kernel_only unique_pair
assert_kernel_only correct
assert_kernel_only count
assert_kernel_only readback

end TetraStereo.Engine.RingProtonBounds
