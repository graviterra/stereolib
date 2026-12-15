import TetraStereo.Combinatorics.UniversalPathExchangeGraph
import TetraStereo.Combinatorics.UniversalPathHydrogenCore
import TetraStereo.Combinatorics.UniversalPathDecoration

/-! # Exchanging inside each patch versus one assignment for the octagon

Even two noncrossing completions can pass every local patch modulo
exchange and fail joint registration with fixed carbon labels. -/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Exchange
open HexagonStrip Reach Cycle Decorated

def edge8 (i j : Label) := j = i+1 ∨ i = j+1

private theorem spine : Backbone edge8 (fun i => i+1) (fun i => i-1) :=
  ⟨fun _ _ h => Or.symm h,fun _ => .inl rfl,fun _ => .inr (sub_add_cancel ..).symm⟩

private def level (i : Label) : ℕ := min i.val (8-i.val)

private theorem levels (i j : Label) (close : Near (Star edge8) 3 i j) :
    level j ≤ level i + 3 ∧ level i ≤ level j + 3 := by
  have step : ∀ x y : Label, (x = y ∨ edge8 x y) →
      level y ≤ level x + 1 ∧ level x ≤ level y + 1 := by unfold edge8; decide +kernel
  obtain ⟨n,le,w,walk,ends⟩ := close
  have aux (t) (ht : t ≤ n) :
      level (w t) ≤ level (w 0) + t ∧ level (w 0) ≤ level (w t) + t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have s := step _ _ (walk t ht)
      have h := ih (by omega)
      omega
  have d := aux n le_rfl
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

private theorem apart (i j : Label) (near : Near (Star edge8) 3 i j)
    (hi : point false i 2 ≠ 0) (hj : point false j 2 ≠ 0) : i = j := by
  have ends (x : Label) (h : point false x 2 ≠ 0) : x = 0 ∨ x = 4 := by
    fin_cases x <;> simp [point] at h ⊢
  have gap := levels i j near
  rcases ends i hi with rfl|rfl <;> rcases ends j hj with rfl|rfl <;> first | rfl | exact absurd gap (by decide)

theorem patches (ρ : ℝ) (W : Set (Atom Label))
    (close : ∀ x ∈ W, ∀ y ∈ W, Near (bond edge8) 3 x y) :
    ∃ b, ∀ x ∈ W, ∀ y ∈ W,
      Atlas.Height.table (octet false ρ) x y =
      Atlas.Height.table (octet true ρ) (swap b x) (swap b y) := by
  have f : flipped (point false) (fun i => decide (i = 4)) = point true := by
    funext i
    fin_cases i <;> norm_num [flipped,change,point,turn,z,Fin.ext_iff,Matrix.cons_val_two]
  have g : flipped (point false) (fun _ => false) = point false := rfl
  have h := local_exchange spine (fun _ => false) (fun i => decide (i = 4))
    ρ (by decide : 2 ≤ 3) apart W close
  rw [g,f] at h
  have eq (v : Bool) : atoms (·+1) (·-1) (point v) ρ = octet v ρ := by
    funext x
    rcases x with ⟨i,_|e⟩ <;> rfl
  rw [Patch,eq,eq] at h
  exact h

theorem incompatible {ρ : ℝ} (pos : 0 < ρ) (short : ρ < threshold)
    (limit : ρ ≤ 4/5) :
    Clear false ρ ∧ Clear true ρ ∧
    (∀ W : Set (Atom Label), (∀ x ∈ W, ∀ y ∈ W, Near (bond edge8) 3 x y) →
      ∃ b, ∀ x ∈ W, ∀ y ∈ W,
        Atlas.Height.table (octet false ρ) x y =
        Atlas.Height.table (octet true ρ) (swap b x) (swap b y)) ∧
    ∀ b, ¬ Reads3 (bond edge8) (octet false ρ) (octet true ρ ∘ exchange b) := by
  have cycle : Cyclic (bond edge8) := ⟨fun _ => Or.inl rfl,fun _ _ => rfl⟩
  exact ⟨(clear_iff false ⟨pos,limit⟩).mpr (.inr short),
    (clear_iff true ⟨pos,limit⟩).mpr (.inl rfl),patches ρ,
    no_match (bond_sym spine.sym) cycle pos⟩

assert_kernel_only patches
assert_kernel_only incompatible
end TetraStereo.Combinatorics.UniversalStereo.Path.Exchange
