import TetraStereo.Combinatorics.UniversalAtlasHeightCount

/-!
# Three fixed rows can leave a full Boolean cube of completions

Use the origin and the first two unit vectors as the triangle. The
third unit vector is the reference. Each further label has its own
first coordinate and height +1 or -1. Every bit pattern is injective.
This includes zero further labels and hence one possible table.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas.Height.Cube
open HexagonStrip
open scoped InnerProductSpace

noncomputable section

abbrev Label (k : ℕ) := Fin 4 ⊕ Fin k
variable {k : ℕ}

def base : Fin 4 → V :=
  ![!₂[0,0,0],!₂[1,0,0],!₂[0,1,0],!₂[0,0,1]]

def point (f : Fin k → Bool) : Label k → V :=
  Sum.elim base fun i => !₂[(i.val:ℝ)+2,0,if f i then 1 else -1]

def start (k : ℕ) := point (k := k) (fun _ => false)

abbrev A : Label k := .inl 0
abbrev B : Label k := .inl 1
abbrev C : Label k := .inl 2
abbrev R : Label k := .inl 3

@[local simp] private theorem third (x y z : ℝ) : ![x,y,z] (2:Fin 3) = z := rfl
@[local simp] private theorem baseC (s t u v : V) : ![s,t,u,v] (2:Fin 4) = u := rfl
@[local simp] private theorem baseR (s t u v : V) : ![s,t,u,v] (3:Fin 4) = v := rfl

theorem area_one (k : ℕ) : area (start k) A B C = 1 := by
  unfold area gram
  simp only [PiLp.inner_apply]
  norm_num [start,point,A,B,C,base,Fin.sum_univ_succ]

theorem height (f : Fin k → Bool) (i : Label k) :
    vol (point f) A B C i = point f i 2 := by
  rw [vol,volumeAt,det]
  simp [A,B,C,point,base]

theorem ref (k : ℕ) : vol (start k) A B C R ≠ 0 := by
  rw [start,height]
  norm_num [point,base,R]

theorem distinct (f : Fin k → Bool) : Function.Injective (point f) := by
  intro i j eq
  have x := congrArg (fun v : V => v 0) eq
  have y := congrArg (fun v : V => v 1) eq
  have z := congrArg (fun v : V => v 2) eq
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      fin_cases i <;> fin_cases j <;>
        first | rfl | solve | norm_num [point,base] at x | norm_num [point,base] at y |
          norm_num [point,base] at z
    | inr j =>
      fin_cases i <;> norm_num [point,base] at x <;> linarith [Nat.cast_nonneg (α := ℝ) j.val]
  | inr i =>
    cases j with
    | inl j =>
      fin_cases j <;> norm_num [point,base] at x <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]
    | inr j =>
      simp [point] at x
      exact congrArg Sum.inr (Fin.ext x)

private theorem distance (p : Label k → V) (i j : Label k) :
    table p i j = (p i 0-p j 0)^2 + (p i 1-p j 1)^2 + (p i 2-p j 2)^2 := by
  rw [table,← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [Fin.sum_univ_succ]
  ring

theorem shared (f : Fin k → Bool) : Rows A B C (start k) (point f) := by
  intro i hi j
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  cases j with
  | inl j => rcases hi with rfl|rfl|rfl <;> rfl
  | inr j =>
    rw [distance,distance]
    rcases hi with rfl|rfl|rfl <;> cases h : f j <;>
      norm_num [A,B,C,start,point,base,h]

def member (f : Fin k → Bool) : Fiber (start k) A B C :=
  ⟨table (point f),point f,shared f,distinct f,rfl⟩

theorem member_injective (k : ℕ) : Function.Injective (member (k := k)) := by
  intro f g eq
  funext i
  have h : table (point f) R (.inr i) = table (point g) R (.inr i) :=
    congrArg (fun D : Fiber (start k) A B C => D.val R (.inr i)) eq
  rw [distance,distance] at h
  cases hf : f i <;> cases hg : g i <;> first | rfl | norm_num [R,point,base,hf,hg] at h

theorem slots (k : ℕ) : Nat.card (Slots (start k) A B C R) = k := by
  let f : Fin k → Slots (start k) A B C R := fun i => ⟨.inr i,by simp [R],by
    rw [start,height]
    norm_num [point]⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j h
      exact Sum.inr.inj (congrArg Subtype.val h)
    rintro ⟨i,ne,nz⟩
    cases i with
    | inr i => exact ⟨i,rfl⟩
    | inl i =>
      rw [start,height] at nz
      fin_cases i <;> norm_num [point,base,R] at ne nz
      exact (ne rfl).elim
  simpa using (Nat.card_congr (Equiv.ofBijective f bij)).symm

theorem sharp (k : ℕ) : Nat.card (Fiber (start k) A B C) = 2^k := by
  have pos : 0 < area (start k) A B C := by rw [area_one]; exact one_pos
  haveI := Finite.of_injective _ (code_injective pos (ref k))
  apply le_antisymm
  · simpa only [slots] using upper pos (ref k)
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ (member_injective k)

assert_kernel_only distinct
assert_kernel_only shared
assert_kernel_only member_injective
assert_kernel_only slots
assert_kernel_only sharp

end
end TetraStereo.Combinatorics.UniversalStereo.Atlas.Height.Cube
