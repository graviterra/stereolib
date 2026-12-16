import TetraStereo.Combinatorics.UniversalMolFluxDepthRingSlot
import TetraStereo.Combinatorics.UniversalMolFluxDepthRingToken

/-!
# Neighbour exchanges in the full cyclic sign word

An exchange is defined on the cycle, including the edge crossing the
chosen cut. At least three consecutive edges have the fixed interior
sign for n ≥ 3. Any exchange leaves one of these untouched, so the
interior sign is invariant. Both changed positions must then lie in
the complementary path.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Flip
variable {n : ℕ} (x y : Record n)

def edge (i : ℕ) : Bool :=
  if h : i < width n then
    if (⟨i,h⟩ : Fin (width n)) ∈ x.2.val then x.1 else !x.1
  else x.1

theorem edge_read (i : Fin (width n)) :
    edge x i.val = if i ∈ x.2.val then x.1 else !x.1 := by
  simp [edge,i.isLt]

theorem edge_mem (i : Fin (width n)) : edge x i.val = x.1 ↔ i ∈ x.2.val := by
  rw [edge_read]
  split <;> simp_all

theorem edge_forced {i : ℕ} (out : width n ≤ i) : edge x i = x.1 := by
  rw [edge,dif_neg (not_lt_of_ge out)]

theorem edge_symbol (w : {w : PackedSigns n // Balanced w}) (i : Fin (width n)) :
    edge (record n w) i.val = Counting.symbol w.val (slot i) := by
  simp only [edge_read,occupied]
  change (if Counting.symbol w.val (slot i) = w.val.1 2 then w.val.1 2 else !(w.val.1 2)) = _
  cases Counting.symbol w.val (slot i) <;> cases w.val.1 2 <;> rfl

def Turn : Prop :=
  ∃ a b : ℕ, a < 4*n+2 ∧ b < 4*n+2 ∧
    (Nat.dist a b = 1 ∨ (a = 0 ∧ b = 4*n+1) ∨ (b = 0 ∧ a = 4*n+1)) ∧
    edge x a ≠ edge x b ∧ edge y a = edge x b ∧ edge y b = edge x a ∧
    ∀ i, i < 4*n+2 → i ≠ a → i ≠ b → edge y i = edge x i

variable {x y : Record n}

theorem direction (hn : 3 ≤ n) (h : Turn x y) : x.1 = y.1 := by
  obtain ⟨a,b,_,_,_,_,_,_,fixed⟩ := h
  have spare : ∃ i, width n ≤ i ∧ i < 4*n+2 ∧ i ≠ a ∧ i ≠ b := by
    by_cases ha : width n ≠ a ∧ width n ≠ b
    · exact ⟨width n,le_rfl,by unfold width; omega,ha⟩
    by_cases hb : width n+1 ≠ a ∧ width n+1 ≠ b
    · exact ⟨width n+1,by omega,by unfold width; omega,hb⟩
    exact ⟨width n+2,by omega,by unfold width; omega,by omega⟩
  obtain ⟨i,out,hi,ia,ib⟩ := spare
  rw [← edge_forced x out,← edge_forced y out,fixed i hi ia ib]

theorem changed_inside (same : x.1 = y.1) {i : ℕ} (ne : edge x i ≠ edge y i) :
    i < width n := by
  by_contra! out
  exact ne ((edge_forced x out).trans (same.trans (edge_forced y out).symm))

theorem internal (hn : 3 ≤ n) (h : Turn x y) :
    ∃ a b : Fin (width n), Nat.dist a.val b.val = 1 ∧
      edge x a.val ≠ edge x b.val ∧ edge y a.val = edge x b.val ∧
      edge y b.val = edge x a.val ∧
      ∀ i : Fin (width n), i ≠ a → i ≠ b → edge y i.val = edge x i.val := by
  have same := direction hn h
  obtain ⟨a,b,_,_,near,ne,ab,ba,fixed⟩ := h
  have inA := changed_inside same (i := a) (by rw [ab]; exact ne)
  have inB := changed_inside same (i := b) (by rw [ba]; exact ne.symm)
  refine ⟨⟨a,inA⟩,⟨b,inB⟩,?_,ne,ab,ba,?_⟩
  · unfold width at inA inB
    exact near.resolve_right (by omega)
  intro i ia ib
  have hi := i.isLt
  unfold width at hi
  exact fixed _ (by omega) (fun e => ia (Fin.ext e)) (fun e => ib (Fin.ext e))

assert_kernel_only edge_read
assert_kernel_only edge_mem
assert_kernel_only edge_forced
assert_kernel_only edge_symbol
assert_kernel_only direction
assert_kernel_only changed_inside
assert_kernel_only internal

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Flip
