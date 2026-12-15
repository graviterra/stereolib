import TetraStereo.Combinatorics.UniversalFlipFanMotion
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# Two linear sweeps for motions of a triangular fan

The inputs include a nonempty complete list of labels, positive
rational lower bound and tip parameters, and a signed rational
orientation code for each tip at each endpoint. The caller supplies
feasible endpoints and a proof that the codes detect exactly the
strict sign changes. In particular code zero is allowed at a flat tip.

The eager arithmetic RAM treats input fields indexed by label as
fixed addresses. The first sweep finds the maximum, starting at zero.
The second records whether any tip reverses and whether any reversing
tip is below the maximum. The last test checks the shared threshold
once. The code returns (any reversal, connected). The count excludes
validation of the premises and rational bit complexity.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip HexagonCage.Runtime

variable {J : Type}

def peakM (k : J → ℚ) : List J → Meter ℚ
  | [] => unitOp 0
  | i :: xs => (peakM k xs).next fun m =>
    (unitOp (decide (m ≤ k i))).localOp fun ok => if ok then k i else m

def sweepM (k a b : J → ℚ) (m : ℚ) : List J → Meter (Bool × Bool)
  | [] => unitOp (false,false)
  | i :: xs => (sweepM k a b m xs).next fun z =>
    ((unitOp (a i * b i)).localOp fun x => decide (x < 0)).next fun flip =>
      let found := unitOp (z.1 || flip)
      let low := (unitOp (decide (k i < m))).localOp fun lt => flip && lt
      let bad := low.localOp fun v => z.2 || v
      found.both bad Prod.mk

def bandM (l L m : ℚ) : Meter Bool :=
  (unitOp (4-m)).next fun x => (unitOp (decide (l ≤ x))).and (unitOp (decide (x ≤ L)))

def runM (xs : List J) (l L : ℚ) (k a b : J → ℚ) : Meter (Bool × Bool) :=
  (peakM k xs).next fun m =>
  (sweepM k a b m xs).next fun z =>
    let ok := ((bandM l L m).or (unitOp (!z.1))).and (unitOp (!z.2))
    ok.localOp fun pass => (z.1,pass)

variable (xs : List J) (l L : ℚ) (k a b : J → ℚ) (m : ℚ)

theorem peakM_steps : (peakM k xs).steps = 3 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [peakM,Meter.next,Meter.localOp,unitOp,ih,List.length_cons]
    omega

theorem sweepM_steps : (sweepM k a b m xs).steps = 9 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [sweepM,Meter.next,Meter.localOp,Meter.both,unitOp,ih,List.length_cons]
    omega

theorem runM_steps : (runM xs l L k a b).steps = 12 * xs.length + 14 := by
  simp only [runM,Meter.next,Meter.localOp,Meter.and,Meter.or,Meter.both,peakM_steps,
    sweepM_steps,bandM,unitOp]
  omega

theorem peakM_le : (peakM k xs).out ≤ m ↔ 0 ≤ m ∧ ∀ i ∈ xs, k i ≤ m := by
  induction xs with
  | nil => simp [peakM,unitOp]
  | cons i xs ih =>
    have e : (peakM k (i :: xs)).out = max (peakM k xs).out (k i) := by
      simp [peakM,Meter.next,Meter.localOp,unitOp,max_def]
    rw [e,max_le_iff,ih]
    simp only [List.forall_mem_cons]
    tauto

theorem sweepM_found :
    (sweepM k a b m xs).out.1 = true ↔ ∃ j ∈ xs, a j*b j < 0 := by
  induction xs with
  | nil => simp [sweepM,unitOp]
  | cons i xs ih =>
    simp only [sweepM,Meter.next,Meter.localOp,Meter.both,unitOp,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.exists_mem_cons_iff,or_comm]

theorem sweepM_low :
    (sweepM k a b m xs).out.2 = true ↔ ∃ j ∈ xs, a j*b j < 0 ∧ k j < m := by
  induction xs with
  | nil => simp [sweepM,unitOp]
  | cons i xs ih =>
    simp only [sweepM,Meter.next,Meter.localOp,Meter.both,unitOp,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,ih,List.exists_mem_cons_iff,or_comm]

theorem runM_reverses :
    (runM xs l L k a b).out.1 = true ↔ ∃ j ∈ xs, a j*b j < 0 :=
  sweepM_found xs k a b (peakM k xs).out

private theorem logic (band found bad : Bool) :
    ((band || !found) && !bad) = true ↔
      (found = true → band = true) ∧ ¬ bad = true := by
  cases band <;> cases found <;> cases bad <;> decide

private theorem runM_pass :
    (runM xs l L k a b).out.2 = true ↔
      ((∃ j ∈ xs, a j*b j < 0) → 4-(peakM k xs).out ∈ Set.Icc l L) ∧
      ¬ (∃ j ∈ xs, a j*b j < 0 ∧ k j < (peakM k xs).out) := by
  simp only [runM,Meter.next,Meter.localOp,Meter.and,Meter.or,Meter.both,unitOp,
    logic,sweepM_found,sweepM_low]
  simp [bandM,Meter.next,Meter.and,Meter.both,unitOp,Set.mem_Icc]

variable {xs l L k a b}

theorem runM_spec (full : ∀ i, i ∈ xs) (hk : ∀ i, 0 < k i) :
    (runM xs l L k a b).out.2 = true ↔
      ∀ j, a j*b j < 0 → 4-k j ∈ Set.Icc l L ∧ ∀ i, k i ≤ k j := by
  rw [runM_pass]
  let m := (peakM k xs).out
  have ub (i : J) : k i ≤ m := ((peakM_le xs k m).mp le_rfl).2 i (full i)
  constructor
  · rintro ⟨ok,none⟩ j neg
    have eq : k j = m := (ub j).antisymm (le_of_not_gt fun h => none ⟨j,full j,neg,h⟩)
    rw [eq]
    exact ⟨ok ⟨j,full j,neg⟩,ub⟩
  intro h
  have upper (j : J) (neg : a j*b j < 0) : m ≤ k j :=
    (peakM_le xs k (k j)).mpr ⟨(hk j).le,fun i _ => (h j neg).2 i⟩
  constructor
  · rintro ⟨j,_,neg⟩
    rw [show (peakM k xs).out = k j from (upper j neg).antisymm (ub j)]
    exact (h j neg).1
  rintro ⟨j,_,neg,lt⟩
  exact (upper j neg).not_gt lt

variable {p q : Fin 3 ⊕ J → V}

theorem runM_iff (ne : xs ≠ []) (full : ∀ i, i ∈ xs)
    (hl : 0 < l) (hk : ∀ i, 0 < k i)
    (hp : Model l L (fun i => k i) p) (hq : Model l L (fun i => k i) q)
    (codes : ∀ j, a j*b j < 0 ↔ orient (p ∘ cell j)*orient (q ∘ cell j) < 0) :
    (runM xs l L k a b).out.2 = true ↔ JoinedIn {x | Model l L (fun i => k i) x} p q := by
  obtain ⟨i,_⟩ := List.exists_mem_of_ne_nil xs ne
  letI : Nonempty J := ⟨i⟩
  letI : Finite J := Finite.of_finite_univ ((List.finite_toSet xs).subset fun j _ => full j)
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hk' : ∀ i, (0:ℝ) < k i := by intro j; exact_mod_cast hk j
  rw [runM_spec full hk,family_motion hl' hk' hp hq]
  simp only [codes,Set.mem_Icc]
  norm_cast

theorem runM_volumes (ne : xs ≠ []) (full : ∀ i, i ∈ xs)
    (hl : 0 < l) (hk : ∀ i, 0 < k i)
    (hp : Model l L (fun i => k i) p) (hq : Model l L (fun i => k i) q)
    (ha : ∀ j, (a j : ℝ) = orient (p ∘ cell j))
    (hb : ∀ j, (b j : ℝ) = orient (q ∘ cell j)) :
    (runM xs l L k a b).out.2 = true ↔ JoinedIn {x | Model l L (fun i => k i) x} p q := by
  apply runM_iff ne full hl hk hp hq
  intro j
  rw [← ha,← hb]
  norm_cast

assert_kernel_only runM_steps
assert_kernel_only runM_reverses
assert_kernel_only runM_spec
assert_kernel_only runM_iff
assert_kernel_only runM_volumes

end TetraStereo.Combinatorics.Universal.Flip.Fan
