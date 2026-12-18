import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanSample

/-! # Simultaneous grids on a pair of spheres
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

open Metric Sum
variable {J K : Type*} {N : ℕ} {S : Finset J} {T : Finset K}
  {p : Node J} {q : Node K} {x y : Node (J ⊕ K)} {δ : ℝ}

def readPair (N : ℕ) (x : Node (J ⊕ K)) :=
  (readGrid N (x ∘ inl),readGrid N (x ∘ inr))

theorem on_left (h : Vertex (S.disjSum T) (Sum.elim p q) x) :
    Vertex S p (x ∘ inl) := fun i => by simpa using h (inl i)

theorem on_right (h : Vertex (S.disjSum T) (Sum.elim p q) x) :
    Vertex T q (x ∘ inr) := fun i => by simpa using h (inr i)

variable [Fintype J] [Fintype K]

def duo (J K : Type*) [Fintype J] [Fintype K] :=
  sphere (0 : Space J) 1 ×ˢ sphere (0 : Space K) 1

theorem pair_mem (m : 0 < N) (a : Outer N S p) (b : Outer N T q)
    (h : Vertex (S.disjSum T) (Sum.elim p q) x) : readPair N x ∈ duo J K :=
  ⟨read_sphere m a (on_left h),read_sphere m b (on_right h)⟩

theorem pair_close (d : 0 < δ) (t : Mesh N δ)
    (h : Vertex (S.disjSum T) (Sum.elim p q) x) (u : Vertex (S.disjSum T) (Sum.elim p q) y) :
    dist (readPair N x) (readPair N y) < δ := by
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨read_close d t (on_left h) (on_left u),read_close d t (on_right h) (on_right u)⟩

omit [Fintype K] in
theorem neg_left (m : 0 < N) (a : Outer N S p)
    (h : Vertex (S.disjSum T) (Sum.elim p q) x) :
    readPair N (rev (left J K) (2*N) x) = (-(readPair N x).1,(readPair N x).2) := by
  have r : rev (left J K) (2*N) x ∘ inl = rev univ (2*N) (x ∘ inl) := by
    funext i; simp [rev,left]
  have s : rev (left J K) (2*N) x ∘ inr = x ∘ inr := by funext i; simp [rev,left]
  simp only [readPair,r,s,read_neg m (a.1.vertex (on_left h))]

omit [Fintype J] in
theorem neg_right (m : 0 < N) (b : Outer N T q)
    (h : Vertex (S.disjSum T) (Sum.elim p q) x) :
    readPair N (rev (right J K) (2*N) x) = ((readPair N x).1,-(readPair N x).2) := by
  have r : rev (right J K) (2*N) x ∘ inr = rev univ (2*N) (x ∘ inr) := by
    funext i; simp [rev,right]
  have s : rev (right J K) (2*N) x ∘ inl = x ∘ inl := by funext i; simp [rev,right]
  simp only [readPair,r,s,read_neg m (b.1.vertex (on_right h))]

assert_kernel_only pair_close
assert_kernel_only neg_left
assert_kernel_only neg_right
end
end TetraStereo.Clar.Six.Fan
