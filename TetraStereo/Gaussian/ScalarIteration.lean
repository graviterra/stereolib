import TetraStereo.Gaussian.ScalarAvoidance

/-!
# Graviterra — all power-column inequalities from a single kernel comparison

A column of length n+1 obeys n successive applications of X. On deleting
the last entry its rank is unchanged. The kernel bound for the adjacent
pairs shows that the deleted vertical fibre of the old predicate pays
for one more copy of this rank.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {n : ℕ} {J : Type} [Fintype J]

abbrev Index (n : ℕ) (J : Type) := Fin (n+1) × J
def prev : Fin n × J → Index n J := fun p => (p.1.castSucc,p.2)
def next : Fin n × J → Index n J := fun p => (p.1.succ,p.2)
def first : J → Index n J := fun j => (0,j)
def last : J → Index n J := fun j => (Fin.last n,j)

def list (X : Space S →+ Space S) (P : Set (Index n J → Space S)) :=
  part (residual prev next X) P

def Density (D : Old (Space S)) (X : Space S →+ Space S) (n : ℕ) :=
  ∀ {J : Type} [Fintype J] {P : Set (Index n J → Space S)}, D.has P →
    ((n : ℝ)+1) * rank (list X P) ≤ rank P

def Vertical (D : Old (Space S)) (X : Space S →+ Space S) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I → Space S)}, D.has P →
    ∀ i o : J → I, rank (part (residual i o X) P) ≤ rank (part (select i) P)

theorem labeled (hx : (ambient S).alg.has (ScalarTerms.graph X))
    {P : Set (Index n J → Space S)} (hp : (ambient S).alg.has P) :
    (ambient S).alg.has (list X P) := part_has (graph_residual prev next hx) hp

omit [Fintype J] in
theorem split {x : Index (n+1) J → Space S}
    (hp : select prev x = 0) (hl : select last x = 0) : x = 0 := by
  funext ⟨i,j⟩
  induction i using Fin.lastCases with
  | last => exact congrFun hl j
  | cast i => exact congrFun hp (i,j)

variable {P : Set (Index (n+1) J → Space S)}
omit [Fintype J] in
theorem prefix_subset : select prev '' list X P ⊆ list X (select prev '' P) := by
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨⟨v,hv.1,rfl⟩,(res_zero _ _ _ _).mpr fun p =>
    (res_zero _ _ _ _).mp hv.2 (p.1.castSucc,p.2)⟩

theorem prefix_rank (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hp : (ambient S).alg.has P) : rank (list X P) ≤ rank (list X (select prev '' P)) := by
  have e : rank (list X P) = rank (select prev '' list X P) := by
    apply select_rank (ranks S) (labeled hx hp)
    intro v hv h
    apply split h
    funext j
    exact ((res_zero _ _ _ _).mp hv.2 (Fin.last n,j)).trans
      ((congrArg X (congrFun h (Fin.last n,j))).trans X.map_zero)
  exact e.trans_le (mono (ranks S)
    (image_has (select_has (ambient S).alg prev) (labeled hx hp))
    (labeled hx (image_has (select_has (ambient S).alg prev) hp)) prefix_subset)

theorem density (hd : InAmbient (ambient S) D)
    (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (h : Vertical D X) (n : ℕ) : Density D X n := by
  induction n with
  | zero =>
    intro J _ P hp
    simp only [Nat.cast_zero,zero_add,one_mul]
    exact mono (ranks S) (labeled hx (hd hp)) (hd hp) (fun _ hv => hv.1)
  | succ n ih =>
    intro J _ P hp
    have pre := prefix_rank hx (hd hp)
    have prev_bound := ih (ScalarMatrixRules.map_image (select_has D prev) hp)
    have cost : rank (list X P) ≤ rank (part (select prev) P) := h hp prev next
    have null : rank P = rank (select prev '' P) + rank (part (select prev) P) :=
      nullity (ranks S) (select_has (ambient S).alg prev) (hd hp)
    have add := mul_le_mul_of_nonneg_left pre (show 0 ≤ (n : ℝ) + 1 by positivity)
    rw [Nat.cast_succ,add_mul,one_mul,null]
    exact add_le_add (add.trans prev_bound) cost

#print axioms split
#print axioms prefix_rank
#print axioms density

end Graviterra.ScalarIteration
end
