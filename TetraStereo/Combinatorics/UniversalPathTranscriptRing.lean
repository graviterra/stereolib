import TetraStereo.Combinatorics.UniversalPathTranscriptCount

/-!
# Simple cycles with independent hidden signs at any fixed radius r ≥ 4

Use k blocks of r+1 sites, lifting only the final site of each block.
Every label after the first three sees at least three earlier planar
labels among the preceding four. Wraparound readings do not see any
pair of distinct lifted sites.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Transcript.Ring
open Plane.Frame
noncomputable section
open Classical

variable {n r k : ℕ}

/-- The smaller of the two cyclic separations is at most r. -/
def near (r : ℕ) (i j : Fin n) :=
  (i.val ≤ j.val + r ∧ j.val ≤ i.val + r) ∨
    i.val + n ≤ j.val + r ∨ j.val + n ≤ i.val + r

def lifted (r k : ℕ) : Set (Fin ((r+1)*k)) := {i | r+1 ∣ i.val+1}

private theorem gap {a b : ℕ} (ha : r+1 ∣ a) (hb : r+1 ∣ b)
    (h : b ≤ a + r) : b ≤ a := by
  by_contra! lt
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub hb ha)
  omega

theorem independent (r k : ℕ) : Independent (lifted r k) (near r) := by
  intro i j ij hi hj
  change r+1 ∣ i.val+1 at hi
  change r+1 ∣ j.val+1 at hj
  have size : r+1 ∣ (r+1)*k := dvd_mul_right _ _
  rcases ij with ⟨h,g⟩|h|h
  · exact Fin.ext (by
      have := gap hi hj (by omega)
      have := gap hj hi (by omega)
      omega)
  · have := gap hj (dvd_add hi size) (by omega)
    omega
  have := gap hi (dvd_add hj size) (by omega)
  omega

def blocks (r k : ℕ) : Fin k ≃ lifted r k :=
  let h (j : Fin k) := Nat.mul_le_mul_left (r+1) j.isLt
  let f (j : Fin k) : lifted r k :=
    ⟨⟨(r+1)*(j.val+1)-1,by
      have p : 0 < (r+1)*(j.val+1) := Nat.mul_pos (by omega) (by omega)
      have le : (r+1)*(j.val+1) ≤ (r+1)*k := h j
      omega⟩,by
      change r+1 ∣ (r+1)*(j.val+1)-1+1
      rw [Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))]
      exact dvd_mul_right _ _⟩
  Equiv.ofBijective f (by
    have formula (j : Fin k) : (f j).val.val+1 = (r+1)*(j.val+1) :=
      Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))
    constructor
    · intro i j e
      have eq := formula i
      rw [e,formula] at eq
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < r+1) eq
      exact Fin.ext (by omega)
    intro i
    obtain ⟨a,ha⟩ := (show r+1 ∣ i.val.val+1 from i.property)
    have pos : 0 < a := by
      by_contra! z
      rw [show a = 0 by omega,Nat.mul_zero] at ha
      omega
    have le : a ≤ k := Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < r+1)
    let j : Fin k := ⟨a-1,by omega⟩
    refine ⟨j,Subtype.ext (Fin.ext ?_)⟩
    have eq := formula j
    rw [show j.val+1 = a by exact Nat.sub_add_cancel pos,← ha] at eq
    omega)

private theorem prior (hr : 4 ≤ r) {S : Set (Fin n)} (hs : Independent S (near r))
    (start : ∀ i : Fin n, i.val < 3 → i ∉ S) (i : Fin n) (large : 3 ≤ i.val) :
    ∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      ∀ j ∈ [u,v,w], j ∉ S ∧ j.val < i.val ∧ near r j i := by
  let a : Fin n := ⟨i.val-1,by omega⟩
  let b : Fin n := ⟨i.val-2,by omega⟩
  let c : Fin n := ⟨i.val-3,by omega⟩
  have choose (u v w : Fin n) (lo : i.val ≤ w.val + 4) (wv : w.val < v.val)
      (vu : v.val < u.val) (hi : u.val < i.val) (p : u ∉ S) (q : v ∉ S) (t : w ∉ S) :
      ∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        ∀ j ∈ [u,v,w], j ∉ S ∧ j.val < i.val ∧ near r j i := by
    refine ⟨u,v,w,by omega,by omega,by omega,?_⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> exact ⟨by assumption,by omega,.inl (by omega)⟩
  have alone (j : Fin n) (hj : j ∈ S) (lt : j.val < i.val) (lo : i.val ≤ j.val+4)
      (t : Fin n) (ht : t.val < i.val) (l : i.val ≤ t.val+4) (ne : j.val ≠ t.val) : t ∉ S :=
    fun ft => ne (congrArg Fin.val (hs j t (.inl (by omega)) hj ft))
  by_cases small : i.val = 3
  · apply choose a b c
    all_goals first | apply start | skip
    all_goals (simp only [a,b,c]; omega)
  let d : Fin n := ⟨i.val-4,by omega⟩
  by_cases p : a ∈ S
  · apply choose b c d
    all_goals try apply alone a p
    all_goals (simp only [a,b,c,d]; omega)
  by_cases q : b ∈ S
  · apply choose a c d
    all_goals try apply alone b q
    all_goals (simp only [a,b,c,d]; omega)
  by_cases t : c ∈ S
  · apply choose a b d
    all_goals try apply alone c t
    all_goals (simp only [a,b,c,d]; omega)
  apply choose a b c _ _ _ _ p q t
  all_goals (simp only [a,b,c]; omega)

def plan (hr : 4 ≤ r) (hk : 0 < k) : Plan (lifted r k) (near r) := by
  have size : 3 ≤ (r+1)*k := by
    have h := Nat.mul_le_mul_left (r+1) hk
    rw [Nat.mul_one] at h
    omega
  have first (i : Fin ((r+1)*k)) (hi : i.val < 3) : i ∉ lifted r k := by
    intro h
    have := Nat.le_of_dvd (by omega : 0 < i.val+1) (show r+1 ∣ i.val+1 from h)
    omega
  refine ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,?_,?_,Fin.val,?_⟩
  · intro i hi
    apply first
    simp [Fin.ext_iff] at hi
    omega
  · intro i hi j hj
    left
    simp [Fin.ext_iff] at hi hj
    omega
  intro i hi
  apply prior hr (independent r k) first
  simp [Fin.ext_iff] at hi
  omega

def coord (i : Fin n) : ℝ := i.val

def tables (r k : ℕ) := Fits coord (lifted r k) (near r)

theorem exact (hr : 4 ≤ r) (hk : 0 < k) :
    Nat.card (tables r k) = 2^(k-1) ∧
    (∀ Q, Correct (tables r k) Q → ∀ T ∈ tables r k,
      k-1 ≤ (Policy.trace T Q).length) ∧
    ∃ es, es.length = k-1 ∧ ∃ Q, Correct (tables r k) Q ∧ ∀ T, Policy.trace T Q = es := by
  let s := blocks r k ⟨0,hk⟩
  have inj : Function.Injective (coord (n := (r+1)*k)) := by
    intro i j h
    unfold coord at h
    exact Fin.ext (by exact_mod_cast h)
  have result := And.intro (count coord inj (plan hr hk) (independent r k) s)
    (complexity coord inj (plan hr hk) (independent r k) s)
  rw [← Nat.card_congr (blocks r k),Nat.card_fin] at result
  exact result

assert_kernel_only independent
assert_kernel_only exact
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Transcript.Ring
