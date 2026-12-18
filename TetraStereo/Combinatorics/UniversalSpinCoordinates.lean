import TetraStereo.Combinatorics.UniversalSpinQuotientBase
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.LinearCombination

/-!
# Integer coordinates in the real span of exceptional sign rows

The two internal coordinates are u and v. Each edge contributes p and q.
Four times a row coefficient is readable at any incident edge. This is
also a proof of independence when there are no isolated vertices.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.Lattice
open scoped Classical
variable {X Y : Type} (E : X → Y → Prop)

abbrev Edge := {e : X × Y // E e.1 e.2}
abbrev Slot := Bool ⊕ (Edge E × Bool)

def row : X ⊕ Y → Slot E → ℤ
  | .inl _, .inl _ => 1
  | .inr _, .inl b => if b then -1 else 1
  | .inl i, .inr (e,_) => if i = e.val.1 then -1 else 1
  | .inr j, .inr (e,b) =>
      (if b then -1 else 1) * (if j = e.val.2 then -1 else 1)

theorem odd_row (i) (d) : row E i d % 2 = 1 := by
  rcases i with i|i <;> rcases d with (_|_)|⟨e,(_|_)⟩ <;> simp [row] <;>
    split <;> decide

variable {A D : Type}

def toReal (D : Type) : (D → ℤ) →+ (D → ℝ) where
  toFun z d := (z d : ℝ)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- The integer points of the actual real row span. Adding opposite
rows to the spanning family leaves this subspace unchanged. -/
def sat (r : A → D → ℤ) : AddSubgroup (D → ℤ) :=
  (Submodule.span ℝ (Set.range (fun i => toReal D (r i)))).toAddSubgroup.comap (toReal D)

theorem mem_sat [Fintype A] (r : A → D → ℤ) (z : D → ℤ) :
    z ∈ sat r ↔ ∃ c : A → ℝ, ∀ d, ∑ i, c i * (r i d : ℝ) = (z d : ℝ) := by
  change toReal D z ∈ Submodule.span ℝ (Set.range (fun i => toReal D (r i))) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro c
  rw [funext_iff]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

theorem scaled_mem [Fintype A] (r : A → D → ℤ) (z : D → ℤ) (c : A → ℤ)
    (k : ℤ) (nz : k ≠ 0) (eq : ∀ d, ∑ i, c i * r i d = k * z d) : z ∈ sat r := by
  refine (mem_sat r z).mpr ⟨fun i => (c i : ℝ) / k, fun d => ?_⟩
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  apply (div_eq_iff (by exact_mod_cast nz : (k : ℝ) ≠ 0)).mpr
  rw [mul_comm (z d : ℝ)]
  exact_mod_cast eq d

variable [Fintype X] [Fintype Y] {R : Type} [CommRing R]

def form (c : X ⊕ Y → R) (d : Slot E) : R := ∑ i, c i * (row E i d : R)

theorem uv (c : X ⊕ Y → R) :
    form E c (.inl false) = (∑ i, c (.inl i)) + ∑ j, c (.inr j) ∧
    form E c (.inl true) = (∑ i, c (.inl i)) - ∑ j, c (.inr j) := by
  simp [form, Fintype.sum_sum_type, row, sub_eq_add_neg]

private theorem flip_sum {J : Type} [Fintype J] (b : J → R) (k : J) :
    ∑ j, b j * ((if j = k then -1 else 1 : ℤ) : R) = (∑ j, b j) - 2 * b k := by
  have h (j) : b j * ((if j = k then -1 else 1 : ℤ) : R) =
      b j - (if j = k then 2 * b k else 0) := by
    split <;> simp_all
    ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  simp

theorem pq (c : X ⊕ Y → R) (e : Edge E) :
    form E c (.inr (e,false)) =
      form E c (.inl false) - 2 * (c (.inl e.val.1) + c (.inr e.val.2)) ∧
    form E c (.inr (e,true)) =
      form E c (.inl true) - 2 * (c (.inl e.val.1) - c (.inr e.val.2)) := by
  have a := flip_sum (fun i => c (.inl i)) e.val.1
  have b := flip_sum (fun j => c (.inr j)) e.val.2
  rw [(uv E c).1, (uv E c).2]
  simp only [form, Fintype.sum_sum_type, row, Bool.false_eq_true, if_false, if_true,
    one_mul, neg_mul, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, a, b]
  constructor <;> ring

/-- A choice of a neighbor at each vertex. -/
structure Cover (E : X → Y → Prop) where
  left : ∀ i, ∃ j, E i j
  right : ∀ j, ∃ i, E i j

namespace Cover
variable {E} (H : Cover E)

def le (i : X) : Edge E := ⟨(i,(H.left i).choose), (H.left i).choose_spec⟩
def re (j : Y) : Edge E := ⟨((H.right j).choose,j), (H.right j).choose_spec⟩

/-- Integer numerators, computed without solving a linear system. -/
def num (z : Slot E → ℤ) : X ⊕ Y → ℤ
  | .inl i => z (.inl false) + z (.inl true) -
      z (.inr (H.le i,false)) - z (.inr (H.le i,true))
  | .inr j => z (.inl false) - z (.inl true) -
      z (.inr (H.re j,false)) + z (.inr (H.re j,true))

theorem recover (z : Slot E → ℤ) (c : X ⊕ Y → R) (t : R)
    (h : ∀ d, form E c d = t * (z d : R)) (i) :
    t * (H.num z i : R) = 4 * c i := by
  rcases i with i|j
  · have a := pq E c (H.le i)
    rw [h,h,h,h] at a
    change _ = _ - 2 * (c (.inl i) + _) ∧ _ = _ - 2 * (c (.inl i) - _) at a
    rw [num]
    push_cast
    linear_combination -a.1 - a.2
  · have a := pq E c (H.re j)
    rw [h,h,h,h] at a
    change _ = _ - 2 * (_ + c (.inr j)) ∧ _ = _ - 2 * (_ - c (.inr j)) at a
    rw [num]
    push_cast
    linear_combination -a.1 + a.2

theorem quarters (z : Slot E → ℤ) (hz : z ∈ sat (row E)) (d) :
    form E (H.num z) d = 4 * z d := by
  obtain ⟨c,hc⟩ := (mem_sat _ _).mp hz
  have hr : ∀ i, (H.num z i : ℝ) = 4 * c i := by
    simpa only [one_mul] using H.recover z c 1 (by simpa only [one_mul, form] using hc)
  have e : ∑ i, (H.num z i : ℝ) * (row E i d : ℝ) = 4 * (z d : ℝ) := by
    simp_rw [hr, mul_assoc, ← Finset.mul_sum, hc]
  simp only [form, Int.cast_id]
  exact_mod_cast e

theorem left_sum (z : Slot E → ℤ) (hz : z ∈ sat (row E)) :
    ∑ i : X, H.num z (.inl i) = 2 * (z (.inl false) + z (.inl true)) := by
  obtain ⟨u,v⟩ := uv E (H.num z)
  rw [H.quarters z hz] at u v
  omega

theorem right_sum (z : Slot E → ℤ) (hz : z ∈ sat (row E)) :
    ∑ j : Y, H.num z (.inr j) = 2 * (z (.inl false) - z (.inl true)) := by
  obtain ⟨u,v⟩ := uv E (H.num z)
  rw [H.quarters z hz] at u v
  omega

theorem edge_sum (z : Slot E → ℤ) (hz : z ∈ sat (row E)) (e : Edge E) :
    H.num z (.inl e.val.1) + H.num z (.inr e.val.2) =
      2 * (z (.inl false) - z (.inr (e,false))) := by
  have a := (pq E (H.num z) e).1
  rw [H.quarters z hz, H.quarters z hz] at a
  omega

assert_kernel_only quarters

end Cover
end TetraStereo.Combinatorics.SpinReturn.Lattice
