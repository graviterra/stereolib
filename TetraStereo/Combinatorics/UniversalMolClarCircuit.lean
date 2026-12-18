import TetraStereo.Combinatorics.UniversalMolClarNullity
import TetraStereo.Combinatorics.UniversalMolClarRays

/-! # Spanning transition circuits force indecomposability -/
namespace TetraStereo.Clar.Matching
open Finset Equiv Columns MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {P Q : Drawing E}

def Spanning (P Q : Drawing E) :=
  ∀ B : I → Prop, (∀ r, B (P.val.symm (Q.val r)) ↔ B r) →
    ∀ i j, B i ↔ B j

theorem Spanning.flat (h : Spanning P Q) {z : Bits I} (p : fits P.val z) (q : fits Q.val z)
    (i j : I) : z (.inr i) = z (.inr j) := by
  have c (r : I) : z (.inr (P.val.symm (Q.val r))) = z (.inr r) := by
    rw [←p,P.val.apply_symm_apply,q]
  exact (h (fun t => z (.inr t) = z (.inr j)) (fun r => by dsimp only; rw [c]) i j).mpr rfl

theorem Spanning.common (h : Spanning P Q) (z : Bits I) :
    compatible (duo P Q) z ↔ ∀ i j, z (.inl i) = z (.inr j) := by
  have eq : compatible (duo P Q) z ↔ fits P.val z ∧ fits Q.val z := by
    have k (U V : Perm I) (g : code U V = code P.val Q.val) :
        fits U z ∧ fits V z ↔ fits P.val z ∧ fits Q.val z := by
      simp only [fits,←forall_and]
      apply forall_congr'
      intro i
      rcases Sym2.eq_iff.mp (show s(U i,V i) = s(P.val i,Q.val i) from congrFun g i) with
        ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] 
      tauto
    exact k _ _ (duo P Q).property.choose_spec.2.2
  rw [eq]
  refine ⟨?_,fun e => ⟨fun _ => e _ _, fun _ => e _ _⟩⟩
  rintro ⟨p,q⟩ i j
  obtain ⟨r,rfl⟩ := P.val.surjective i
  exact (p r).trans (h.flat p q r j)

theorem Spanning.same {R S : Drawing E} (h : Spanning P Q) (k : Spanning R S) :
    entry (duo P Q) = entry (duo R S) := by
  funext z; rw [entry,entry,h.common,k.common]

variable [Fintype I] {a b : Coeff E} {f g : Poly (Sites I)}
theorem Spanning.uncut (h : Spanning P Q) {U : Finset (Sites I)}
    (p : internal P.val U) (q : internal Q.val U) : U = ∅ ∨ U = univ := by
  have k : ∀ i j, Sum.inr i ∈ U ↔ Sum.inr j ∈ U :=
    h (fun r => Sum.inr r ∈ U) (fun r => by dsimp only; rw [←p,P.val.apply_symm_apply,q])
  have t (l i : I) : Sum.inl l ∈ U ↔ Sum.inr i ∈ U := by
    obtain ⟨r,rfl⟩ := P.val.surjective l
    exact (p r).trans (k r i)
  by_cases nz : ∃ r : I, Sum.inr r ∈ U
  · obtain ⟨r,m⟩ := nz
    right; apply eq_univ_of_forall
    rintro (l|j)
    · exact (t l r).mpr m
    · exact (k j r).mpr m
  left
  apply eq_empty_of_forall_notMem
  rintro (l|j) e
  · exact nz ⟨l,(t l l).mp e⟩
  · exact nz ⟨j,e⟩

theorem from_signal (c : Chart E) (a : Coeff E) :
    ∃ u : Expansion E (wave a), ∀ P : Drawing E, P.val ∈ u.s ↔ a P ≠ 0 := by
  obtain ⟨u⟩ := (wave_in a).expansion
  refine ⟨u,fun P => ?_⟩
  obtain ⟨x,hx⟩ := isolated c P
  rw [u.active_iff P x hx]
  change outcomes (wave a) x ≠ 0 ↔ _
  rw [wave_eval,signal_apply]
  simp [hx]

theorem Spanning.indivisible (h : Spanning P Q) (c : Chart E)
    (hu : a P ≠ 0) (hv : a Q ≠ 0) (e : ProductAcross f.vars (wave a)) :
    f.vars = ∅ ∨ f.vars = univ := by
  obtain ⟨u,k⟩ := from_signal c a
  have closed := e.closed c u
  exact h.uncut (closed _ ((k P).mpr hu)) (closed _ ((k Q).mpr hv))

theorem based_empty {x : Bits I} (b : Based (pt x) f) (t : Thin f) (e : f.vars = ∅) :
    f = 1 := by
  apply corners_ext t (fun _ => by simp)
  intro z
  rw [map_one,onVars (p := f) (h := pt x) (by simp [e])];exact b

theorem Spanning.only_conjugate (h : Spanning P Q) (c : Chart E)
    (hu : a P ≠ 0) (hv : a Q ≠ 0) {x : Bits I} (ba : Based (pt x) (wave a))
    (bg : Based (pt x) g) (e : normSq g = normSq (wave a)) :
    g = wave a ∨ g = bar (wave a) := by
  obtain ⟨_,r⟩ := split_exists ba
  obtain ⟨p,q,bp,bq,k,rfl⟩ := r.two (realGrid (point_grid x)) ⟨bg,e⟩
  have t := Columns.thin (wave_in a)
  have sep := (slice_divisor t ba bp ⟨q,k⟩).1
  have u : Thin (p*q) := k ▸ t
  rcases h.indivisible c hu hv sep with empty|full
  · rw [k,based_empty bp (Thin.right (by rwa [mul_comm]) bq bp) empty,map_one]
    exact Or.inl rfl
  have v : q.vars = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun i hi => disjoint_left.mp (disjointThin bp bq u) (by rw [full];simp) hi
  rw [k,based_empty bq (u.right bp bq) v,mul_one,mul_one]
  exact Or.inr rfl

assert_kernel_only Spanning.same
assert_kernel_only Spanning.only_conjugate
end
end TetraStereo.Clar.Matching
