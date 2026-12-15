import TetraStereo.Combinatorics.UniversalGaugeTripodCycle
import Mathlib.Data.List.Nodup

/-!
# The two strands form a simple cycle

The sign of z−x separates the strands. Each repeating block is in its
own strip of width two, using x except on the forward A layer where z
serves instead. At the two ends, the links are checked separately.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod.Ribbon

def pick : Bool → Cell → Index
  | false => Prod.fst
  | true => Prod.snd

def dim (s : Bool) (p : Index) := if s then p.2.2 else p.1
def cut (s : Bool) (i : ℕ) : ℤ := 2*i + if s then 1 else 0

def upper (s : Bool) (p : Index) :=
  p.1 ≤ p.2.2 ∧
  (s = true → p.1 = p.2.2 → p.1 < p.2.1) ∧
  (s = false → p.1 = p.2.2 → p.1 = p.2.1) ∧
  (s = false → p.1 % 2 = 1 → p.2.1 = p.1+2)

def lower (s : Bool) (p : Index) :=
  p.2.2 < p.1 ∧
  (s = true → p.2.2+1 = p.1 → p.2.1 = p.1) ∧
  (s = false → p.2.2+1 = p.1 → p.1 % 2 = 1)

variable {s : Bool} {n i : ℕ} {p : Index}

theorem shift_map (s : Bool) (cs : List Cell) (d : Index) :
    (cs.map (shift d)).map (pick s) = (cs.map (pick s)).map (d + ·) := by
  cases s <;> rw [List.map_map,List.map_map] <;> rfl

private theorem forward_bounds (h : p ∈ (forward.map (pick s)).map (spine i + ·)) :
    upper s p ∧ cut s i ≤ dim s p ∧ dim s p < cut s (i+1) := by
  cases s <;> simp [forward,pick] at h <;>
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [upper,dim,cut,spine,coord] <;> omega

private theorem backward_bounds (h : p ∈ (backward.map (pick s)).map (spine i + ·)) :
    lower s p ∧ 2*(i:ℤ)+2 ≤ p.1 ∧ p.1 ≤ 2*(i:ℤ)+3 := by
  cases s <;> simp [backward,pick] at h <;>
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [lower,spine,coord] <;> omega

theorem up_bounds (h : p ∈ (up n).map (pick s)) :
    upper s p ∧ dim s p < cut s n := by
  induction n with
  | zero => exact (List.not_mem_nil h).elim
  | succ n ih =>
    rw [up,List.map_append,shift_map,List.mem_append] at h
    rcases h with l|r
    · obtain ⟨u,d⟩ := ih l
      exact ⟨u,d.trans (by unfold cut; omega)⟩
    exact ⟨(forward_bounds r).1,(forward_bounds r).2.2⟩

theorem down_bounds (h : p ∈ (down n).map (pick s)) :
    lower s p ∧ 2 ≤ p.1 ∧ p.1 ≤ 2*(n:ℤ)+1 := by
  induction n with
  | zero => exact (List.not_mem_nil h).elim
  | succ n ih =>
    rw [down,List.map_append,shift_map,List.mem_append] at h
    rcases h with l|r
    · obtain ⟨d,a,b⟩ := backward_bounds l
      exact ⟨d,by omega,by omega⟩
    obtain ⟨d,a,b⟩ := ih r
    exact ⟨d,a,by omega⟩

theorem up_nodup (n : ℕ) (s : Bool) : ((up n).map (pick s)).Nodup := by
  have unit : (forward.map (pick s)).Nodup := by cases s <;> decide
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [up,List.map_append,shift_map]
    apply ih.append (unit.map (add_right_injective _))
    intro p l r
    exact not_lt.mpr (forward_bounds r).2.1 (up_bounds l).2

theorem down_nodup (n : ℕ) (s : Bool) : ((down n).map (pick s)).Nodup := by
  have unit : (backward.map (pick s)).Nodup := by cases s <;> decide
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [down,List.map_append,shift_map]
    apply List.Nodup.append (unit.map (add_right_injective _)) ih
    intro p l r
    have h := (backward_bounds l).2.1
    have k := (down_bounds r).2.2
    omega

theorem loop_nodup (positive : 0 < n) (s : Bool) : ((loop n).map (pick s)).Nodup := by
  simp only [loop,List.map_append,List.map_singleton]
  refine List.Nodup.append ((up_nodup n s).append (List.nodup_singleton _) ?_)
    ((down_nodup n s).append (List.nodup_singleton _) ?_) ?_
  · intro p l r
    rw [List.mem_singleton] at r
    subst p
    have h := up_bounds l
    cases s <;> simp [pick,cross,upper,dim,cut,side,spine,coord,e] at h
    omega
  · intro p l r
    rw [List.mem_singleton] at r
    subst p
    have h := (down_bounds l).2.1
    cases s <;> norm_num [pick,close,side,spine,coord,e] at h
  intro p l r
  rw [List.mem_append,List.mem_singleton] at l r
  rcases l with l|rfl
  · have h := (up_bounds l).1.1
    rcases r with r|rfl
    · exact not_lt.mpr h (down_bounds r).1.1
    cases s <;> norm_num [pick,close,side,spine,coord,e] at h
  rcases r with r|r
  · have h := (down_bounds r).1
    cases s <;> simp [pick,cross,lower,side,spine,coord,e] at h
  cases s <;> simp [pick,close,cross,side,spine,coord,e] at r <;> omega

theorem center_free (n i : ℕ) : spine i ∉ (loop n).map Prod.snd := by
  change spine i ∉ (loop n).map (pick true)
  simp only [loop,List.map_append,List.mem_append,List.map_singleton,List.mem_singleton]
  rintro ((l|l)|(r|r))
  · have h := (up_bounds l).1
    simp [upper,spine,coord] at h
  · simp [pick,cross,side,spine,coord,e] at l
    omega
  · have h := (down_bounds r).1.1
    simp [spine,coord] at h
  simp [pick,close,side,spine,coord,e] at r
  omega

theorem single_attachment (h : p ∈ (loop n).map Prod.fst) (k : Near p (spine i)) :
    p = spine i := by
  change p ∈ (loop n).map (pick false) at h
  simp only [loop,List.map_append,List.mem_append,List.map_singleton,List.mem_singleton] at h
  obtain ⟨_|a,k⟩ := k
  · simpa [offset] using k.symm
  exfalso
  rcases h with (l|rfl)|(r|rfl)
  · have b := (up_bounds l).1
    rcases p with ⟨x,y,z⟩
    fin_cases a <;> simp [upper,spine,coord,offset,e] at b k <;> omega
  · fin_cases a <;> simp [pick,cross,spine,coord,offset,e] at k <;> omega
  · have b := (down_bounds r).1
    rcases p with ⟨x,y,z⟩
    fin_cases a <;> simp [lower,spine,coord,offset,e] at b k <;> omega
  fin_cases a <;> simp [pick,close,side,spine,coord,offset,e] at k <;> omega

assert_kernel_only up_bounds
assert_kernel_only down_bounds
assert_kernel_only loop_nodup
assert_kernel_only center_free
assert_kernel_only single_attachment
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod.Ribbon
