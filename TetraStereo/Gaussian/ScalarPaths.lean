import TetraStereo.Gaussian.ScalarIteration

/-!
# Graviterra — the cost of a path in an old linear relation

For n successive transitions the total rank is at most the rank of
the input domain plus n times the vertical rank. Reachable endpoints
need not exhaust the input domain.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {n : ℕ} {J : Type} [Fintype J]
  {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)}

def start (R : Set (J ⊕ J → Space S)) := select Sum.inl '' R

def edge (n : ℕ) : J ⊕ J → Index (n+1) J :=
  Sum.elim (fun j => ((Fin.last n).castSucc,j)) last

def paths (R : Set (J ⊕ J → Space S)) : (n : ℕ) → Set (Index n J → Space S)
  | 0 => select first ⁻¹' start R
  | n+1 => (select prev ⁻¹' paths R n) ∩ (select (edge n) ⁻¹' R)

theorem start_old (hr : D.has R) : D.has (start R) :=
  ScalarMatrixRules.map_image (select_has D Sum.inl) hr

theorem old (hr : D.has R) (n : ℕ) : D.has (paths R n) := by
  induction n with
  | zero => exact D.pull first (start_old hr)
  | succ n ih => exact D.cap (D.pull prev ih) (D.pull (edge n) hr)

theorem first_bound (hr : (ambient S).alg.has R) : rank (paths R 0) ≤ rank (start R) := by
  have hp := old hr 0
  have h : rank (paths R 0) = rank (select first '' paths R 0) := by
    apply select_rank (ranks S) hp
    intro v _ he
    funext ⟨i,j⟩
    have e : i = 0 := Fin.ext (by omega)
    rw [e]
    exact congrFun he j
  exact h.trans_le (mono (ranks S)
    (image_has (select_has (ambient S).alg first) hp) (start_old hr) (image_subset_iff.mpr
      fun _ hx => hx))

def VerticalIn (R : Set (J ⊕ J → Space S)) (Z : Set (J → Space S)) : Prop :=
  ∀ v ∈ R, v ∘ Sum.inl = 0 → v ∘ Sum.inr ∈ Z

theorem cost (hr : (ambient S).alg.has R) (hz : (ambient S).alg.has Z)
    (det : VerticalIn R Z) (n : ℕ) :
    rank (paths R n) ≤ rank (start R) + (n : ℝ) * rank Z := by
  induction n with
  | zero => simpa only [Nat.cast_zero,zero_mul,add_zero] using first_bound hr
  | succ n ih =>
    have hp := old hr (n+1)
    have sel := select_has (ambient S).alg (prev (J := J) (n := n+1))
    have le : rank (select prev '' paths R (n+1)) ≤ rank (paths R n) :=
      mono (ranks S) (image_has sel hp) (old hr n) (image_subset_iff.mpr (fun _ h => h.1))
    have vert : rank (part (select prev) (paths R (n+1))) ≤ rank Z := by
      have ht := part_has sel hp
      have eq := select_rank (ranks S) ht last (fun _ h e => split h.2 e)
      refine eq.trans_le (mono (ranks S) (image_has (select_has (ambient S).alg last) ht) hz ?_)
      rintro _ ⟨v,hv,rfl⟩
      exact det (select (edge n) v) hv.1.2 (funext fun j => congrFun hv.2 (Fin.last n,j))
    have eq : rank (paths R (n+1)) = rank (select prev '' paths R (n+1)) +
        rank (part (select prev) (paths R (n+1))) := nullity (ranks S) sel hp
    rw [eq,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact add_le_add (le.trans ih) vert

#print axioms old
#print axioms first_bound
#print axioms cost

end Graviterra.ScalarIteration
end
