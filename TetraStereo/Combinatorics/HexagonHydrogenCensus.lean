import TetraStereo.Combinatorics.HexagonHydrogenSharp

/-!
# Six-ring census in the induced eighteen-carbon cage

The atom indices follow the site's order in the template. Start a
simple six-cycle at its least index and traverse toward the lesser
of its two neighbours to count it once. The opposite spans are
reported in units of 1/27 of squared carbon bond length.
-/

namespace TetraStereo.Combinatorics.HexagonHydrogen

open HexagonFrame HexagonStrip
open scoped InnerProductSpace
noncomputable section

namespace Census

abbrev I := Fin 18

def atom : I → Code :=
  ![K.X,K.A,K.B,K.U,K.Ct,K.I,K.W,K.Df,K.Y,K.M,K.N,K.R,K.P,K.Q,K.K₁,K.L,K.S,K.T]

def adjacent : I → List I :=
  ![[1,2,9],[0,3,6],[0,5,8],[1,4,12],[3,5,10],[2,4,13],
    [1,7,14],[6,8,11],[2,7,16],[0,10],[4,9],[7,12,13],
    [3,11,15],[5,11,17],[6,15],[12,14],[8,17],[13,16]]

theorem site_order : (List.finRange 18).map atom = bridged.sites := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem exact_adjacency : ∀ i j : I, j ∈ adjacent i ↔ Linked bridged (atom i) (atom j) :=
  by decide +kernel

theorem site_mem (i : I) : atom i ∈ bridged.sites := by
  rw [← site_order]
  exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩

theorem real_adjacency {a b c : V} (T : Tetra a b c) (O : V) (i j : I) :
    j ∈ adjacent i ↔ ‖point O a b c (atom i) - point O a b c (atom j)‖^2 = 1 := by
  rw [exact_adjacency]
  exact ((chart_induced T O bridged_exact.1).2.2 _ (site_mem i) _ (site_mem j)).symm

abbrev Six := I × I × I × I × I × I

private instance : DecidableEq Six := by unfold Six; infer_instance

def above (a i : I) := (adjacent i).filter fun j => decide (a < j)

def tours : List Six :=
  (List.finRange 18).flatMap fun a =>
  (above a a).flatMap fun b =>
  (above a b).flatMap fun c =>
  (above a c).flatMap fun d =>
  (above a d).flatMap fun e =>
  ((above a e).filter fun f => decide ([a,b,c,d,e,f].Nodup ∧ b < f ∧ a ∈ adjacent f)).map
    fun f => (a,b,c,d,e,f)

theorem tours_iff (a b c d e f : I) :
    (a,b,c,d,e,f) ∈ tours ↔
    (b ∈ adjacent a ∧ a < b) ∧ (c ∈ adjacent b ∧ a < c) ∧
    (d ∈ adjacent c ∧ a < d) ∧ (e ∈ adjacent d ∧ a < e) ∧
    (f ∈ adjacent e ∧ a < f) ∧ [a,b,c,d,e,f].Nodup ∧ b < f ∧ a ∈ adjacent f := by
  simp only [tours,above,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_finRange,
    decide_eq_true_eq,Prod.mk.injEq,true_and]
  constructor
  · rintro ⟨i,j,hj,k,hk,l,hl,m,hm,n,⟨hn,h⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨hj,hk,hl,hm,hn,h⟩
  · rintro ⟨hb,hc,hd,he,hf,h⟩
    exact ⟨a,b,hb,c,hc,d,hd,e,he,f,⟨hf,h⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

def opposite (s : Six) : ℤ × ℤ × ℤ :=
  let (i,j,k,l,m,n) := s
  (sq (atom i - atom l),sq (atom j - atom m),sq (atom k - atom n))

def boat (s : Six) : Bool :=
  decide (opposite s ∈ [(75,99,99),(99,75,99),(99,99,75)])

def chair (s : Six) : Bool := decide (opposite s = (99,99,99))

set_option maxHeartbeats 4000000 in
theorem six_ring_census :
    tours.Nodup ∧ tours.length = 11 ∧ (tours.filter boat).length = 9 ∧
    (tours.filter chair).length = 2 ∧
    tours.filter chair = [(0,1,6,7,8,2),(3,4,5,13,11,12)] := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem distinct_atoms : ∀ i j : I, atom i = atom j ↔ i=j := by decide +kernel

/-- Two chair decks with three links. The six remaining vertices
add three paths of length three. -/
def iceane : List (I × I) :=
  [(0,1),(1,6),(6,7),(7,8),(8,2),(2,0),
   (3,4),(4,5),(5,13),(13,11),(11,12),(12,3),
   (1,3),(2,5),(7,11)]

def extra : List (I × I) :=
  [(0,9),(9,10),(10,4),(6,14),(14,15),(15,12),(8,16),(16,17),(17,13)]

theorem decks_and_bridges : ∀ i j : I,
    j ∈ adjacent i ↔ (i,j) ∈ iceane ++ extra ∨ (j,i) ∈ iceane ++ extra := by
  decide +kernel

def realOpposite (O a b c : V) (s : Six) : ℝ × ℝ × ℝ :=
  let p := fun i => point O a b c (atom i)
  let (i,j,k,l,m,n) := s
  (‖p i - p l‖^2,‖p j - p m‖^2,‖p k - p n‖^2)

theorem real_class {a b c : V} (T : Tetra a b c) (O : V) (s : Six) :
    (chair s = true → realOpposite O a b c s = (11/3,11/3,11/3)) ∧
    (boat s = true → realOpposite O a b c s ∈
      [(25/9,11/3,11/3),(11/3,25/9,11/3),(11/3,11/3,25/9)]) := by
  have eq : realOpposite O a b c s =
      (((opposite s).1:ℝ)/27,((opposite s).2.1:ℝ)/27,((opposite s).2.2:ℝ)/27) := by
    obtain ⟨i,j,k,l,m,n⟩ := s
    simp only [realOpposite,opposite,sq_point T]
  rw [eq]
  simp only [chair,boat,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    rw [h]; norm_num
  · rintro (h|h|h) <;> rw [h] <;> norm_num

assert_kernel_only distinct_atoms
assert_kernel_only decks_and_bridges
assert_kernel_only real_class
assert_kernel_only site_order
assert_kernel_only exact_adjacency
assert_kernel_only real_adjacency
assert_kernel_only tours_iff
assert_kernel_only six_ring_census

end Census

end
end TetraStereo.Combinatorics.HexagonHydrogen
