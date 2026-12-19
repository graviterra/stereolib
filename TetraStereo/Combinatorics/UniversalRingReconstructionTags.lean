import TetraStereo.Combinatorics.UniversalRingReconstructionCell

/-!
# Intrinsic site tags on a generic probe

The tag of a site is its set of squared distances. With three or more
freely moving sites these tags generically distinguish every site. The
test needs neither the marking nor an ordering of the other sites.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Recover
open Universal.Choice.Orbit Equiv Set HexagonStrip Filter Topology
noncomputable section
variable {I : Type}

def tag (P : Table I) (i : I) := Set.range (fun j => P (i,j))

theorem tag_action (P : Table I) (g : Perm I) (i : I) :
    tag (relabel g P) i = tag P (g i) := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨g j,rfl⟩
  rintro ⟨j,rfl⟩
  exact ⟨g.symm j,by simp [relabel]⟩

theorem tag_free {P : Table I} (sep : Function.Injective (tag P)) : free P := by
  intro g a
  apply Equiv.ext
  intro i
  apply sep
  rw [← tag_action,(relabel_iff g P).mpr a]
  rfl

variable [Fintype I]

private def clean (r : I × I × I × I) : Set (I → V) :=
  {p | r.1 ≠ r.2.1 → r.1 ≠ r.2.2.1 → r.1 ≠ r.2.2.2 →
    table p (r.1,r.2.1) ≠ table p r.2.2}

omit [Fintype I] in
private theorem clean_open (r : I × I × I × I) : IsOpen (clean r) := by
  rcases r with ⟨i,k,j,l⟩
  by_cases h : i ≠ k ∧ i ≠ j ∧ i ≠ l
  · have eq : clean (i,k,j,l) = {p : I → V | table p (i,k) ≠ table p (j,l)} := by
      ext p
      exact ⟨fun e => e h.1 h.2.1 h.2.2,fun e _ _ _ => e⟩
    rw [eq]
    exact (isClosed_eq ((continuous_apply (i,k)).comp continuous_table)
      ((continuous_apply (j,l)).comp continuous_table)).isOpen_compl
  have un : clean (i,k,j,l) = univ := by
    ext p
    exact iff_of_true (fun a b c => (h ⟨a,b,c⟩).elim) (mem_univ _)
  rw [un]
  exact isOpen_univ

omit [Fintype I] in
private theorem clean_dense (r : I × I × I × I) : Dense (clean r) := by
  classical
  rcases r with ⟨i,k,j,l⟩
  apply dense_iff_inter_open.mpr
  rintro U hu ⟨p,hp⟩
  have ct : Continuous (fun v : V => Function.update p i v) :=
    continuous_const.update i continuous_id
  have ds := interior_eq_empty_iff_dense_compl.mp
    (interior_sphere' (p k) ‖p j - p l‖)
  obtain ⟨v,hv,ok⟩ := ds.exists_mem_open (hu.preimage ct) ⟨p i,by simpa using hp⟩
  refine ⟨_,ok,?_⟩
  intro a b c eq
  change i ≠ k at a
  change i ≠ j at b
  change i ≠ l at c
  change ‖Function.update p i v i - Function.update p i v k‖^2 =
    ‖Function.update p i v j - Function.update p i v l‖^2 at eq
  rw [Function.update_self,Function.update_of_ne a.symm,Function.update_of_ne b.symm,
      Function.update_of_ne c.symm,sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at eq
  exact hv (Metric.mem_sphere.mpr ((dist_eq_norm v (p k)).trans eq))

theorem tag_dense (hn : 3 ≤ Fintype.card I) :
    Dense {p : I → V | Function.Injective (tag (table p))} := by
  classical
  apply (dense_iInter_of_isOpen clean_open clean_dense).mono
  intro p hp i j eq
  by_contra ne
  have small : ({i,j} : Finset I).card < (Finset.univ : Finset I).card := by
    have b := Finset.card_insert_le i ({j} : Finset I)
    rw [Finset.card_singleton] at b
    rw [Finset.card_univ]
    omega
  obtain ⟨k,_,nk⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at nk
  have v : table p (i,k) ∈ tag (table p) i := ⟨k,rfl⟩
  rw [eq] at v
  obtain ⟨l,w⟩ := v
  change table p (j,l) = table p (i,k) at w
  by_cases a : i = l
  · subst l
    have e : table p (k,i) = table p (j,i) := by
      rw [show table p (k,i) = table p (i,k) by simp [table,norm_sub_rev (p k)],w]
    exact (Set.mem_iInter.mp hp (k,i,j,i)) nk.1 nk.2 nk.1 e
  exact (Set.mem_iInter.mp hp (i,k,j,l)) (Ne.symm nk.1) ne a w.symm

/-- Such probes are available arbitrarily close in every open pose window. -/
theorem tagged_near (hn : 3 ≤ Fintype.card I)
    {U : Set (I → V)} (hu : IsOpen U) {p : I → V} (hp : p ∈ U) :
    ∃ᶠ q in 𝓝 p, q ∈ U ∧ table q ∈ cell (table p) ∧ Function.Injective (tag (table q)) ∧
      ∀ g : Perm I, Preserved (table p) g → relabel g (table q) ∈ table '' U := by
  have n := (cell_open (table p)).mem_nhds (center (table p))
  have u : ∀ᶠ q in 𝓝 p, q ∈ U := hu.mem_nhds hp
  apply ((mem_closure_iff_frequently.mp (tag_dense hn p)).and_eventually
    (u.and (nearby_copies hu hp n))).mono
  rintro q ⟨a,v,s⟩
  exact ⟨v,(s (Equiv.refl I) (fun _ _ => rfl)).1,a,fun g e => (s g e).2⟩

assert_kernel_only tag_action
assert_kernel_only tag_free
assert_kernel_only tag_dense
assert_kernel_only tagged_near

end
end TetraStereo.Combinatorics.RingBoundary.Recover
