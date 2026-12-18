import TetraStereo.Combinatorics.UniversalMolClarParityCoboundary

/-! # The recursive cubical color count

The empty list represents the background color alone. On adjoining
a new color the cochain is the coboundary of the previous one,
discarding faces with any unwanted color. Iterated cancellation
shows that nonzero weight requires the presence of every color.
-/
namespace TetraStereo.Clar.Parity
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} {p x : Node ι} {S : Finset ι} {i : ι}

def Vertex (S : Finset ι) (p x : Node ι) :=
  ∀ j, x j = p j ∨ (j ∈ S ∧ x j = p j + 1)

theorem bottom (S : Finset ι) (p : Node ι) : Vertex S p p := fun _ => .inl rfl

theorem Vertex.low (h : Vertex (S.erase i) p x) : Vertex S p x :=
  fun j => (h j).imp id (fun k => ⟨mem_of_mem_erase k.1,k.2⟩)

theorem Vertex.same (h : Vertex (S.erase i) p x) : x i = p i :=
  (h i).resolve_right fun k => notMem_erase _ _ k.1

theorem Vertex.high (m : i ∈ S) (h : Vertex (S.erase i) (up p i) x) : Vertex S p x := by
  intro j
  by_cases k : j = i
  · subst j;exact .inr ⟨m,h.same.trans (up_same ..)⟩
  have n := h j
  rw [up_other _ k] at n
  exact n.imp id fun v => ⟨mem_of_mem_erase v.1,v.2⟩

abbrev Paint (ι : Type*) := Node ι → Option ι

def Color (L : List ι) (b : Option ι) := b = none ∨ ∃ i ∈ L, b = some i

@[simp] theorem background (L : List ι) : Color L none := .inl rfl
@[simp] theorem foreground (L : List ι) (i : ι) : Color L (some i) ↔ i ∈ L := by simp [Color]
@[simp] theorem shade (L : List ι) (i : ι) (b : Option ι) :
    Color (i :: L) b ↔ b = some i ∨ Color L b := by
  cases b <;> simp

def Good (c : Paint ι) (L : List ι) (S : Finset ι) (p : Node ι) :=
  ∀ x, Vertex S p x → Color L (c x)

def weight (c : Paint ι) : List ι → Value ι
  | [] => fun S p => if Good c [] S p then 1 else 0
  | i :: L => fun S p => if Good c (i :: L) S p then bd (weight c L) S p else 0

variable {c : Paint ι} {L : List ι}

theorem good (n : weight c L S p ≠ 0) : Good c L S p := by
  cases L <;> simp only [weight] at n <;> split at n <;> first | assumption | contradiction

theorem Good.low (h : Good c L S p) (i) : Good c L (S.erase i) p :=
  fun x t => h x t.low

theorem Good.high (h : Good c L S p) (m : i ∈ S) : Good c L (S.erase i) (up p i) :=
  fun x t => h x (t.high m)

theorem missing_head (h : Good c L S p) (i : ι) : weight c (i :: L) S p = 0 := by
  simp only [weight]
  split
  · cases L with
    | nil =>
      apply sum_eq_zero
      intro j m
      simp only [weight,if_pos (h.low j),if_pos (h.high m),twice]
    | cons a L =>
      rw [← bd_bd (weight c L) S p]
      apply sum_congr rfl
      intro j m
      simp only [weight,if_pos (h.low j),if_pos (h.high m)]
  rfl

theorem full (n : weight c L S p ≠ 0) (b) (m : Color L b) :
    ∃ x, Vertex S p x ∧ c x = b := by
  induction L generalizing S p with
  | nil =>
    have u := good n _ (bottom S p)
    simp [Color] at m u
    exact ⟨p,bottom S p,u.trans m.symm⟩
  | cons i L ih =>
    rcases (shade L i b).mp m with eq|k
    · subst b
      by_contra! miss
      exact n (missing_head (fun x hx => ((shade L i _).mp (good n _ hx)).resolve_left
        (miss x hx)) i)
    by_contra! miss
    apply n
    simp only [weight,if_pos (good n)]
    apply sum_eq_zero
    intro j hj
    have lo : weight c L (S.erase j) p = 0 := by
      by_contra v
      obtain ⟨x,h,e⟩ := ih v k
      exact miss _ h.low e
    have hi : weight c L (S.erase j) (up p j) = 0 := by
      by_contra v
      obtain ⟨x,h,e⟩ := ih v k
      exact miss _ (h.high hj) e
    rw [lo,hi,add_zero]

assert_kernel_only missing_head
assert_kernel_only full
end
end TetraStereo.Clar.Parity
