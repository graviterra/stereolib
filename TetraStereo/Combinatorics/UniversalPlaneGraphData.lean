import TetraStereo.Combinatorics.UniversalPlaneWires
import TetraStereo.Combinatorics.UniversalPlaneCopiesLayout
import TetraStereo.Combinatorics.UniversalPlaneNAEBounds

/-!
# Explicit list of rational squared distances

Three readings per non-hub label specify the frame. Each clause adds
three copy readings and three hub readings. The list retains the three
diagonal zeros and both directions of the anchor pairs. Counting list
entries is therefore different from counting undirected graph edges.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
open NAE HexagonStrip

abbrev Link (I : Type) := I × I × ℚ

def Embedded {I : Type} (es : List (Link I)) :=
  ∃ p : I → V, Function.Injective p ∧ ∀ e ∈ es, ‖p e.1 - p e.2.1‖^2 = (e.2.2:ℝ)

private theorem uniform {A B : Type} (xs : List A) (f : A → List B) (k : ℕ)
    (eq : ∀ a, (f a).length = k) :
    (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,eq,ih,List.length_cons,Nat.succ_mul,add_comm]

private def labels (n : ℕ) : List (Label n) :=
  (List.finRange 3).map Sum.inl ++ (List.finRange n).flatMap
    fun i => [.inr (i,false),.inr (i,true)]

private theorem full (n : ℕ) (i : Label n) : i ∈ labels n := by
  rcases i with i|⟨i,b⟩
  · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,by cases b <;> simp⟩)

private theorem label_count (n : ℕ) : (labels n).length = 3 + 2*n := by
  rw [labels,List.length_append,List.length_map,uniform _ _ 2 (fun _ => rfl),
    List.length_finRange,List.length_finRange,mul_comm n]

theorem sites_card (n m : ℕ) : Fintype.card (Sites n m) = 3+2*n+7*m := by
  simp only [Sites,Label,Literal,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool]
  ring

variable {n m : ℕ} (C : Fin m → Clause n)

def anchorLink (j i : Label (n+3*m)) : Link (Sites n m) :=
  (.inl i,.inl j,(frame _).D j i)

def wireLink (j : Fin m) (k : Fin 3) : Link (Sites n m) :=
  (.inl (.inr (slot n j k)),.inl (.inr (origin m (pick (C j) k))),wire C j k)

def legLink (n : ℕ) (j : Fin m) (k : Fin 3) : Link (Sites n m) :=
  (.inr j,.inl (.inr (slot n j k)),41/16)

def links : List (Link (Sites n m)) :=
  let F := frame (n+3*m)
  ([F.a,F.b,F.c].flatMap fun j => (labels _).map (anchorLink (n := n) (m := m) j)) ++
    (List.finRange m).flatMap fun j =>
      (List.finRange 3).flatMap fun k => [wireLink C j k,legLink n j k]

theorem links_all (P : Link (Sites n m) → Prop) :
    (∀ e ∈ links C, P e) ↔
      (∀ j ∈ [(frame (n+3*m)).a,(frame (n+3*m)).b,(frame (n+3*m)).c],
        ∀ i, P (anchorLink j i)) ∧
      ∀ j k, P (wireLink C j k) ∧ P (legLink n j k) := by
  simp only [links,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map,full,
    List.mem_finRange,forall_const,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,and_true]

theorem links_length : (links C).length = 3*(3+2*(n+3*m)) + 6*m := by
  unfold links
  rw [List.length_append,uniform _ _ (3+2*(n+3*m)) (fun _ => by rw [List.length_map,label_count]),
    uniform _ _ 6 (fun _ => by rw [uniform _ _ 2 (fun _ => rfl),List.length_finRange]),
    List.length_finRange,mul_comm m]
  rfl

theorem bounded_wire (j : Fin m) (k : Fin 3) :
    ∃ d : ℕ, d ≤ (n+3*m)^2 ∧ wire C j k = (d:ℚ) := by
  let i := (slot n j k).1
  let r := (origin m (pick (C j) k)).1
  have le : r.val ≤ i.val := by
    dsimp [i,r,slot,origin]
    omega
  refine ⟨(i.val-r.val)^2,Nat.pow_le_pow_left (by omega) _,?_⟩
  change ((i.val:ℚ)+2-((r.val:ℚ)+2))^2 = _
  rw [Nat.cast_pow,Nat.cast_sub le]
  ring

theorem links_bounded (e : Link (Sites n m)) (he : e ∈ links C) :
    ∃ d : ℕ, d ≤ 16*((n+3*m+1)^2+2) ∧ 16*e.2.2 = (d:ℚ) := by
  suffices all : ∀ v ∈ links C, ∃ d : ℕ, d ≤ 16*((n+3*m+1)^2+2) ∧ 16*v.2.2 = (d:ℚ) from
    all e he
  rw [links_all]
  constructor
  · intro j _ i
    obtain ⟨d,b,eq⟩ := bounded_rows j i
    exact ⟨16*d,by omega,by simp [anchorLink,eq]⟩
  intro j k
  have le : (n+3*m)^2 ≤ (n+3*m+1)^2 := Nat.pow_le_pow_left (by omega) _
  have one : 1 ≤ (n+3*m+1)^2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨d,b,eq⟩ := bounded_wire C j k
  exact ⟨⟨16*d,by omega,by simp [wireLink,eq]⟩,⟨41,by omega,by norm_num [legLink]⟩⟩

assert_kernel_only sites_card
assert_kernel_only links_all
assert_kernel_only links_length
assert_kernel_only bounded_wire
assert_kernel_only links_bounded

end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
