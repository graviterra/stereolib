import TetraStereo.Combinatorics.UniversalMolClarStripWalk

/-! # The three possible directed steps in the cell lattice

Each direction has an integer longitudinal coordinate gaining one
on that step and at most zero on the other steps. Its transverse
coordinate records the parallel line. Two distinct directed steps
always complete a directed triangle.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section

inductive Direction where
  | diagonal
  | vertical
  | horizontal
  deriving DecidableEq

def along (d : Direction) (p : Point) (z : ℤ) : Point :=
  match d with
  | .diagonal => (p.1 + z, p.2 - z)
  | .vertical => (p.1, p.2 + z)
  | .horizontal => (p.1 - z, p.2)

def forward (d : Direction) (p : Point) := along d p 1

def lengthwise (d : Direction) (p : Point) : ℤ :=
  match d with
  | .diagonal => p.1
  | .vertical => p.2
  | .horizontal => -p.1 - p.2

def across (d : Direction) (p : Point) : ℤ :=
  match d with
  | .diagonal => p.1 + p.2
  | .vertical => p.1
  | .horizontal => p.2

def Arrow (p q : Point) := ∃ d : Direction, q = forward d p

@[simp] theorem zero_along (d : Direction) (p : Point) : along d p 0 = p := by
  cases d <;> simp [along]

theorem add_along (d : Direction) (p : Point) (z w : ℤ) :
    along d (along d p z) w = along d p (z + w) := by
  cases d <;> simp [along,add_assoc,sub_sub]

theorem shift (d : Direction) (p : Point) (z : ℤ) :
    lengthwise d (along d p z) = lengthwise d p + z := by
  cases d <;> simp only [lengthwise,along];omega

theorem parallel (d : Direction) (p : Point) (z : ℤ) :
    across d (along d p z) = across d p := by
  cases d <;> simp only [across,along];omega

theorem recover {d : Direction} {p q : Point} (h : across d q = across d p) :
    q = along d p (lengthwise d q - lengthwise d p) := by
  cases d <;> simp only [across,lengthwise,along] at * <;>
    exact Prod.ext (by omega) (by omega)

theorem triangle {d b : Direction} (p : Point) (h : d ≠ b) :
    Arrow (forward b (forward d p)) p := by
  cases d <;> cases b <;> first
  | exact False.elim (h rfl)
  | refine ⟨.diagonal,?_⟩;simp [forward,along] <;> omega
  | refine ⟨.vertical,?_⟩;simp [forward,along] <;> omega
  | refine ⟨.horizontal,?_⟩;simp [forward,along]

theorem step_length (d : Direction) {p q : Point} (a : Arrow p q) :
    lengthwise d p - 1 ≤ lengthwise d q ∧ lengthwise d q ≤ lengthwise d p + 1 ∧
      (lengthwise d q = lengthwise d p + 1 → across d p = across d q) := by
  obtain ⟨b,rfl⟩ := a
  cases d <;> cases b <;> simp [lengthwise,across,forward,along] <;> omega

theorem skew (d : Direction) (p : Point) :
    ∃ q, Arrow p q ∧ across d p < across d q := by
  cases d
  · exact ⟨_,⟨.vertical,rfl⟩,by simp [across,forward,along]⟩
  · exact ⟨_,⟨.diagonal,rfl⟩,by simp [across,forward,along]⟩
  · exact ⟨_,⟨.vertical,rfl⟩,by simp [across,forward,along]⟩

theorem skew' (d : Direction) (p : Point) :
    ∃ q, Arrow p q ∧ across d q < across d p := by
  cases d
  · exact ⟨_,⟨.horizontal,rfl⟩,by simp [across,forward,along]⟩
  · exact ⟨_,⟨.horizontal,rfl⟩,by simp [across,forward,along]⟩
  · exact ⟨_,⟨.diagonal,rfl⟩,by simp [across,forward,along]⟩

theorem Arrow.sites {p q : Point} (a : Arrow p q) :
    ∃ r l, Neighbor l r ∧ start r l = p ∧ finish r l = q := by
  obtain ⟨d,rfl⟩ := a
  cases d
  · exact ⟨east p,east p,.inl ⟨rfl,rfl⟩,by simp,by simp [forward,along,east,south]⟩
  · exact ⟨north p,east (north p),.inr (.inl ⟨rfl,rfl⟩),by simp,by simp [forward,along,north]⟩
  · exact ⟨p,north p,.inr (.inr ⟨rfl,rfl⟩),by simp,by simp [forward,along,west]⟩

theorem Arrow.bond {r l : Point} (n : Neighbor l r) :
    Arrow (start r l) (finish r l) := by
  rcases around n with rfl|rfl|rfl
  · exact ⟨.diagonal,by simp [forward,along,west,south]⟩
  · exact ⟨.vertical,by simp [forward,along,south]⟩
  · exact ⟨.horizontal,by simp [forward,along,west]⟩

variable {I : Type*} {E : I → I → Prop} {a : Chart E} {B : Finset Point}
  {S : Finset (Face B)}

theorem Arrow.edge [Fintype I] (G : Solid a B) (out : none ∉ S)
    {f : Face B} (m : f ∈ S) {p : Point} (z : Arrow (pos f) p) :
    ∃ e : Edge E, (net a B).s e = f ∧ (net a B).t e = face B p := by
  obtain ⟨r,l,n,s,t⟩ := z.sites
  have hf := read_pos out m
  have h : start r l ∈ B := s.symm ▸ actual out (hf.symm ▸ m)
  obtain ⟨e,u,v⟩ := (G.cells r l n).mp (.inl h)
  exact ⟨e,by simp only [net,u,v,s,hf],by simp only [net,u,v,t]⟩

theorem Arrow.of_edge (out : none ∉ S) {e : Edge E} (h : PairIn (net a B) S e) :
    Arrow (pos ((net a B).s e)) (pos ((net a B).t e)) := by
  simp only [net]
  rw [at_pos out h.1,at_pos out h.2]
  exact Arrow.bond (a.near _ _ e.property)

assert_kernel_only triangle
assert_kernel_only Arrow.edge
assert_kernel_only Arrow.of_edge
end
end TetraStereo.Clar.Hex.Strip
