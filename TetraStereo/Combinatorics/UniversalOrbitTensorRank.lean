import TetraStereo.KernelOnly
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Continuation states and exact ranks of Boolean cuts

For arbitrary Boolean relations distinct nonempty continuation sets
are the minimal lossless messages on extendable prefixes. Matrix rank
is bounded by this number. If overlapping rows coincide then an identity
minor realizes the bound over every field. In particular this proves
the cut-rank step for the shared labels and their local renamings in
OpenAI, Arithmetic tensor geometry (2026), Appendix A.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
open Set
variable {X Y : Type}

def support (R : X → Y → Prop) :=
  {s : Set Y | s.Nonempty ∧ ∃ x, s = {y | R x y}}

def Rect (R : X → Y → Prop) : Prop :=
  ∀ x u y v, R x y → R u y → R u v → R x v

noncomputable def incidence (R : X → Y → Prop) (K : Type) [Field K] : Matrix X Y K := by
  classical
  exact Matrix.of fun x y => if R x y then 1 else 0

theorem marker_of_encoding (R : X → Y → Prop) {T : Type} (send : X → T)
    (read : T → Y → Prop) (correct : ∀ x y, read (send x) y ↔ R x y) :
    Nonempty (↥(support R) ↪ T) := by
  choose pick hp using (show ∀ s : support R, ∃ x, s.val = {y | R x y} from fun s => s.property.2)
  refine ⟨⟨fun s => send (pick s),?_⟩⟩
  intro a b e
  change send (pick a) = send (pick b) at e
  apply Subtype.ext
  rw [hp,hp]
  ext y
  rw [mem_setOf,mem_setOf,← correct,← correct,e]

theorem feasible_encoding (R : X → Y → Prop) :
    ∃ send : {x // ∃ y, R x y} → ↥(support R),
      ∀ x y, y ∈ (send x).val ↔ R x.val y :=
  ⟨fun x => ⟨_,x.property,x.val,rfl⟩,fun _ _ => Iff.rfl⟩

theorem minimal (R : X → Y → Prop) {T : Type} (send : {x // ∃ y, R x y} → T)
    (read : T → Y → Prop) (correct : ∀ x y, read (send x) y ↔ R x.val y) :
    Nonempty (↥(support R) ↪ T) := by
  have hit (s : support R) : ∃ x : {x // ∃ y, R x y}, s.val = {y | R x.val y} := by
    obtain ⟨x,hx⟩ := s.property.2
    exact ⟨⟨x,by simpa only [hx,Set.Nonempty,mem_setOf] using s.property.1⟩,hx⟩
  choose pick hp using hit
  refine ⟨⟨fun s => send (pick s),?_⟩⟩
  intro a b e
  change send (pick a) = send (pick b) at e
  apply Subtype.ext
  rw [hp,hp]
  ext y
  rw [mem_setOf,mem_setOf,← correct,← correct,e]

theorem same_or_disjoint {R : X → Y → Prop} (rect : Rect R)
    (a b : support R) {y} (ha : y ∈ a.val) (hb : y ∈ b.val) : a = b := by
  obtain ⟨x,e⟩ := a.property.2
  obtain ⟨u,f⟩ := b.property.2
  rw [e] at ha
  rw [f] at hb
  apply Subtype.ext
  rw [e,f]
  exact Set.ext fun v => ⟨rect u x y v hb ha,rect x u y v ha hb⟩

variable [Fintype X] [Fintype Y] (R : X → Y → Prop) (K : Type) [Field K]

omit [Fintype X] in
theorem upper : (incidence R K).rank ≤ Nat.card ↥(support R) := by
  classical
  let A : Matrix X (support R) K := Matrix.of fun x s => if s.val = {y | R x y} then 1 else 0
  let B : Matrix (support R) Y K := Matrix.of fun s y => if y ∈ s.val then 1 else 0
  have fact : incidence R K = A * B := by
    ext x y
    rw [Matrix.mul_apply]
    by_cases h : R x y
    · let r : support R := ⟨_,⟨y,h⟩,x,rfl⟩
      rw [Finset.sum_eq_single r]
      · have a : r.val = {y | R x y} := rfl
        have b : y ∈ r.val := h
        simp only [incidence,A,B,Matrix.of_apply,if_pos a,if_pos h,if_pos b,one_mul]
      · intro s _ ne
        have : s.val ≠ {y | R x y} := fun e => ne (Subtype.ext e)
        simp [A,this]
      simp
    simp only [incidence,Matrix.of_apply,if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro s _
    by_cases e : s.val = {y | R x y}
    · simp [B,e,h]
    simp [A,e]
  rw [fact,Nat.card_eq_fintype_card]
  exact (Matrix.rank_mul_le_left _ _).trans A.rank_le_card_width

theorem rank_eq (rect : Rect R) : (incidence R K).rank = Nat.card ↥(support R) := by
  classical
  let J := ↥(support R)
  choose row hr using (show ∀ s : J, ∃ x, s.val = {y | R x y} from fun s => s.property.2)
  choose col hc using (show ∀ s : J, ∃ y, y ∈ s.val from fun s => s.property.1)
  let P : Matrix J X K := Matrix.of fun i x => if x = row i then 1 else 0
  let Q : Matrix Y J K := Matrix.of fun y i => if y = col i then 1 else 0
  have hit (i j : J) : R (row i) (col j) ↔ i = j := by
    constructor
    · exact fun h => same_or_disjoint rect i j (by rw [hr]; exact h) (hc j)
    rintro rfl
    have t := hc i
    rwa [hr] at t
  have minor : P * incidence R K * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply,Finset.sum_eq_single (col j)]
    · rw [Matrix.mul_apply,Finset.sum_eq_single (row i)]
      · simp [P,Q,incidence,hit,Matrix.one_apply]
      · intro x _ ne
        simp [P,ne]
      simp
    · intro y _ ne
      simp [Q,ne]
    simp
  refine le_antisymm (upper R K) ?_
  have b := (Matrix.rank_mul_le_left (P * incidence R K) Q).trans
    (Matrix.rank_mul_le_right P (incidence R K))
  rw [minor,Matrix.rank_one] at b
  rwa [Nat.card_eq_fintype_card]

assert_kernel_only marker_of_encoding
assert_kernel_only feasible_encoding
assert_kernel_only minimal
assert_kernel_only same_or_disjoint
assert_kernel_only upper
assert_kernel_only rank_eq
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
