import TetraStereo.Combinatorics.UniversalModeLiftDecoder
import Mathlib.Data.Fintype.BigOperators

/-! # Decoding without cell labels or a choice of Cartesian axes -/
namespace TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial

noncomputable section

variable {X : Type} [Fintype X]

/-- The measured input is an indexed array of squared distances, in squared
millionths of an ångström. The functions below never receive a cell assignment. -/
def rawDegree (D : X → X → ℝ) (x : X) := (∑ y, edge (D x y)) - 1

def rawCount (D : X → X → ℝ) :=
  ∑ x, ∑ y, (rawDegree D x == 192).toNat *
    ((rawDegree D y == 183).toNat * edge (D x y))

def rawMeasure (D : X → X → ℝ) (k : Nat) :=
  let n := ∑ x, ∑ y, hit k (D x y)
  if k = 6 then n else n / 2

def rawProfile (D : X → X → ℝ) :=
  [rawMeasure D 1,rawMeasure D 2,rawMeasure D 3,rawMeasure D 4,rawMeasure D 5,rawMeasure D 6]

def candidates (s : List Nat) (b : Bool) :=
  reps.filter (fun r => profile r == s && edgeBit r == b)

def readout (D : X → X → ℝ) :=
  candidates (rawProfile D) ((rawCount D / 2) % 2 == 1)

/-- A correspondence is needed only as an existence hypothesis. -/
def Realizes (w : Nat) (D : X → X → ℝ) : Prop :=
  ∃ (p : Frame) (e : Fin 12 × Fin 18 ≃ X), FitsFrame w p ∧
    ∀ (i j : Fin 12) (a b : Fin 18), D (e (i,a)) (e (j,b)) = ds (p i a) (p j b)

attribute [local irreducible] total graphCount degree edge observed inventory measuredProfile
  weight rawMeasure rawCount rawDegree profile edgeBit canonical reps

private def idx (e : Fin 12 × Fin 18 ≃ X) (i a : Nat) : X :=
  e (⟨i % 12, Nat.mod_lt _ (by decide)⟩, ⟨a % 18, Nat.mod_lt _ (by decide)⟩)

private theorem enumerate (e : Fin 12 × Fin 18 ≃ X) (f : X → Nat) :
    (∑ x, f x) = total 12 (fun i => total 18 fun a => f (idx e i a)) := by
  rw [← Equiv.sum_comp e f,Fintype.sum_prod_type]
  simp only [total_eq,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  simp [idx,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt a.isLt]

private theorem pairs (e : Fin 12 × Fin 18 ≃ X) (g : X → X → Nat) :
    (∑ x, ∑ y, g x y) = total 12 fun i => total 12 fun d =>
      total 18 fun a => total 18 fun b => g (idx e i a) (idx e ((i+d)%12) b) := by
  rw [enumerate e]
  apply total_congr
  intro i _
  rw [swap 12 18 (fun d a => total 18 fun b => g (idx e i a) (idx e ((i+d)%12) b))]
  apply total_congr
  intro a _
  rw [enumerate e]
  exact (cycle i (fun j => total 18 fun b => g (idx e i a) (idx e j b))).symm

private def Linked (p : Frame) (e : Fin 12 × Fin 18 ≃ X) (D : X → X → ℝ) : Prop :=
  ∀ i d a b, i < 12 → a < 18 → b < 18 →
    D (idx e i a) (idx e ((i+d)%12) b) = observed p i d a b

omit [Fintype X] in
private theorem relink {p : Frame} {e : Fin 12 × Fin 18 ≃ X} {D : X → X → ℝ}
    (h : ∀ (i j : Fin 12) (a b : Fin 18), D (e (i,a)) (e (j,b)) = ds (p i a) (p j b)) :
    Linked p e D := by
  intro i d a b hi ha hb
  unfold idx observed
  rw [h]
  simp only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_mod]

private theorem degrees {p : Frame} {e : Fin 12 × Fin 18 ≃ X} {D : X → X → ℝ}
    (h : Linked p e D) {i a : Nat} (hi : i < 12) (ha : a < 18) :
    rawDegree D (idx e i a) = degree p i a := by
  unfold degree rawDegree
  rw [enumerate e, ← cycle i]
  apply congrArg (fun n : Nat => n - 1)
  apply total_congr
  intro d _
  apply total_congr
  intro b hb
  rw [h i d a b hi ha hb]

private theorem counted {p : Frame} {e : Fin 12 × Fin 18 ≃ X} {D : X → X → ℝ}
    (h : Linked p e D) : rawCount D = graphCount p := by
  unfold rawCount graphCount
  rw [pairs e]
  apply total_congr
  intro i hi
  apply total_congr
  intro d _
  unfold cross
  apply total_congr
  intro a ha
  rw [degrees h hi ha, total_mul]
  apply congrArg (fun n : Nat => (degree p i a == 192).toNat * n)
  apply total_congr
  intro b hb
  rw [degrees h (Nat.mod_lt _ (by decide)) hb,h i d a b hi ha hb]

private theorem pooled {p : Frame} {e : Fin 12 × Fin 18 ≃ X} {D : X → X → ℝ}
    (h : Linked p e D) (k : Nat) : rawMeasure D k = measure p k := by
  have aux : (∑ x, ∑ y, hit k (D x y)) = inventory p k := by
    unfold inventory
    rw [pairs e,swap 12 12 (fun d i => total 18 fun a => total 18 fun b =>
      hit k (observed p i d a b))]
    apply total_congr
    intro i hi
    apply total_congr
    intro d _
    apply total_congr
    intro a ha
    apply total_congr
    intro b hb
    rw [h i d a b hi ha hb]
  unfold rawMeasure measure
  rw [aux]

/-- The equality is for an arbitrary indexing of the full matrix. -/
theorem unlabelled_count {D : X → X → ℝ} {w : Nat} (hw : w < 4096) (h : Realizes w D) :
    rawCount D = edgeCount w := by
  obtain ⟨p,e,hp,he⟩ := h
  exact (counted (relink he)).trans (graph_count_eq hw hp)

theorem unlabelled_profile {D : X → X → ℝ} {w : Nat} (hw : w < 4096) (h : Realizes w D) :
    rawProfile D = profile w := by
  obtain ⟨p,e,hp,he⟩ := h
  rw [← profile_from_atoms hw hp]
  unfold rawProfile measuredProfile
  simp only [pooled (relink he)]

omit [Fintype X] in
private theorem singleton {l : List Nat} {w : Nat} (nd : l.Nodup)
    (mem : ∀ r, r ∈ l ↔ r = w) : l = [w] := by
  cases l with
  | nil => exact False.elim (List.not_mem_nil ((mem w).mpr rfl))
  | cons r l =>
    have hr := (mem r).mp List.mem_cons_self
    subst r
    cases l with
    | nil => rfl
    | cons s l =>
      have hs := (mem s).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      subst s
      exact False.elim ((List.nodup_cons.mp nd).1 List.mem_cons_self)

omit [Fintype X] in
theorem unique_candidate {w : Nat} (hw : w < 4096) :
    candidates (profile w) (edgeBit w) = [canonical w] := by
  apply singleton (census.2.1.filter _)
  intro r
  simp only [List.mem_filter,Bool.and_eq_true,beq_iff_eq]
  have spec : ∀ t ∈ reps, t < 4096 ∧ canonical t = t := by
    intro t ht
    have z := List.all_eq_true.mp census.2.2.2 t ht
    simpa only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using z
  constructor
  · rintro ⟨hr,matchSig⟩
    obtain ⟨bound,fix⟩ := spec r hr
    exact fix.symm.trans ((edge_bit_resolves r w bound hw).mp matchSig)
  · rintro rfl
    have hr := (normalize hw).1
    obtain ⟨bound,fix⟩ := spec _ hr
    exact ⟨hr,(edge_bit_resolves _ _ bound hw).mpr fix⟩

/-- The decoder sees only the matrix. It returns exactly one representative
even if several cell assignments or underlying words could have produced it. -/
theorem unlabelled_readout {D : X → X → ℝ} {w : Nat} (hw : w < 4096) (h : Realizes w D) :
    readout D = [canonical w] := by
  unfold readout
  rw [unlabelled_profile hw h,unlabelled_count hw h]
  simpa only [edgeBit] using unique_candidate hw

/-- Direct coordinate input. A fit in some ordering suffices. The formula used
to read the points does not take that ordering as an argument. -/
theorem atom_readout {x : X → Point ℝ} {w : Nat} (hw : w < 4096)
    (fit : ∃ e : Fin 12 × Fin 18 ≃ X, ∀ (i : Fin 12) (a : Fin 18),
      Close 100 (x (e (i,a))) (ideal w i a)) :
    readout (fun a b => ds (x a) (x b)) = [canonical w] := by
  obtain ⟨e,h⟩ := fit
  apply unlabelled_readout hw
  refine ⟨fun i a => x (idx e i a),e,?_,?_⟩
  · intro i a hi ha
    simpa only [idx,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt ha] using
      h ⟨i,hi⟩ ⟨a,ha⟩
  · intro i j a b
    simp [idx,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,
      Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt]


assert_kernel_only unlabelled_count
assert_kernel_only unlabelled_profile
assert_kernel_only unique_candidate
assert_kernel_only unlabelled_readout
assert_kernel_only atom_readout

end

end TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial
