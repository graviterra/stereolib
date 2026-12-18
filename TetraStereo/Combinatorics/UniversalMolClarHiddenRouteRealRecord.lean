import TetraStereo.Combinatorics.UniversalMolClarHiddenRouteRealEffects

/-! # Forgetting the real refinement labels preserves arbitrary adaptive effects -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n k : ℕ} (l : Layout I J n)
  {A B : Sites I → Bool} {F G : Sites I → Z → Bra} {pad : Z} {h : Fin n → List Mask}
  {M : (Sites I → Z) → Sites I → Z → Quantum.Obs Bool}

omit [Fintype Z] in
theorem active_leaf {V R : Type*} {ok : (V → Z → R) → Prop} {K : (V → Z) → V → Z → R}
    (e : Policy k ok K) (z) : ok (K z) := by
  obtain ⟨pad,X,g,p⟩ := e
  have h {i A y G} (n : Node pad ok K i A y G) (f : ok G)
      (d : report pad A z = y) : ok (K z) := by
    induction n with
    | done t =>
      have q : z = _ := (show report pad (fun _ => true) z = z by
        funext x; simp [report]).symm.trans d
      rw [q,t]
      exact f
    | @step i A y G B H u t _ _ _ ih =>
      exact ih (report pad B z) ((project u _ _).trans d) t rfl
  exact h p g (by funext i; simp [report])

def expanded (M : (Sites I → Z) → Sites I → Z → Obs Bool)
    (z : Sites I → Z × Component) := expandRows (M (Prod.fst ∘ z))

def expandedIndex : ((Sites I → Z) × (Sites I → Component)) ≃ (Sites I → Z × Component) where
  toFun p i := (p.1 i,p.2 i)
  invFun t := (fun i => (t i).1,fun i => (t i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def pathRecord (M : (Sites I → Z) → Sites I → Z → Obs Bool) (v : Bits I → ℂ)
    (z : Sites I → Z) := record (M z) v z

omit [Fintype I] in
theorem expand_policy (e : Policy k RealEffects M) : Policy k RealFrames (expanded M) :=
  e.map Prod.fst (fun z => (z,(0,false))) (fun _ => rfl) expandRows expanded_real
    (fun _ _ _ t => congrArg realRows t)

theorem expand_record (h : Policy k RealEffects M) (v : Bits I → ℂ) (z : Sites I → Z) :
    pathRecord M v z = ∑ t, pathTable (expanded M) v (expandedIndex (z,t)) := by
  have p := active_leaf h z
  let F := expandRows (M z)
  have e : tens (fun i => M z i (z i)) =
      ∑ t, Product.effect (row F (expandedIndex (z,t))) := by
    funext x y
    simp only [tens,realRows_sum (p _),Fintype.prod_sum,sum_apply,
      Product.effect,row,map_prod,←prod_mul_distrib]
    rfl
  simp only [pathRecord,record,e,read_vector,form_sum,Complex.re_sum,Product.form_effect,
    pathTable,table,observed_dot,←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
  rfl

theorem pathRecord_dist (h : Policy k RealEffects M) {v : Bits I → ℂ}
    (p : energy (vector v) = 1) : Distribution (pathRecord M v) :=
  coarse_dist expandedIndex (expand_record h v)
    (path_dist (expand_policy h) (fun _ f => f.1) p)

theorem Layout.real_effects (e : Policy 3 RealEffects M) :
    variation (pathRecord M (l.cat false)) (pathRecord M (l.cat true)) ≤ Route.bound ^ n :=
  (coarse_le expandedIndex (expand_record e _) (expand_record e _)).trans
    (l.real_frames (expand_policy e))

assert_kernel_only expand_record
assert_kernel_only pathRecord_dist
assert_kernel_only Layout.real_effects

end
end TetraStereo.Clar.Hidden
