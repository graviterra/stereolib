import TetraStereo.Gaussian.ColumnMinimumPatch

/-!
# Graviterra — exact rank decay and the simultaneous Fitting split

On the transient summand, the rank of the n-th power is precisely the
excess of the n-th image rank over its limit. Every commuting map with
arithmetic inverse images preserves both summands, even if its graph
is not old.
-/

noncomputable section
namespace Graviterra.ColumnMinimum.Iteration
open Hat Set Function Topology Filter
variable {S : Hat.System} {I : Type} [Fintype I] {A : Arity S I}
  {t : (I → Space S) →+ (I → Space S)} (H : Iteration A t)

theorem reflects {x} (h : t x ∈ H.transient.val) : x ∈ H.transient.val := by
  obtain ⟨u,hu,v,hv,rfl⟩ := H.decompose x
  rw [map_add] at h
  have e := H.unique (H.transient_stable hu) h (H.permanent_stable hv)
    (zero H.permanent.named) (add_zero _).symm
  rw [H.no_zero hv e.2,add_zero]
  exact hu

theorem reduced (n : ℕ) :
    t^[n] '' H.transient.val = H.transient.val ∩ (H.images n).val := by
  induction n with
  | zero =>
    change id '' H.transient.val = H.transient.val ∩ univ
    rw [image_id,inter_univ]
  | succ n ih =>
    rw [iterate_succ',image_comp,ih,images_succ]
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨H.transient_stable hx.1,x,hx.2,rfl⟩
    rintro _ ⟨h,x,hx,rfl⟩
    exact ⟨x,⟨H.reflects h,hx⟩,rfl⟩

theorem excess (n : ℕ) :
    rank (t^[n] '' H.transient.val) = (H.images n).size - H.permanent.size := by
  have a := modular H.transient.named (H.images n).named
  have e : join H.transient.val (H.images n).val = univ := by
    apply Subset.antisymm (subset_univ _)
    intro v _
    obtain ⟨x,hx,y,hy,rfl⟩ := H.decompose v
    exact ⟨x,hx,y,(show H.permanent ≤ H.images n from iInf_le _ n) hy,rfl⟩
  rw [H.reduced]
  rw [e,← H.total] at a
  unfold Cell.size at *
  linarith only [a]

theorem decay :
    Tendsto (fun n => rank (t^[n] '' H.transient.val)) atTop (𝓝 0) := by
  have h := H.images_limit.sub_const H.permanent.size
  rw [sub_self] at h
  exact h.congr' (Eventually.of_forall fun n => (H.excess n).symm)

theorem simultaneous (s : (I → Space S) →+ (I → Space S))
    (pre : ∀ {P}, Named P → Named (s ⁻¹' P)) (comm : ∀ v, s (t v) = t (s v)) :
    MapsTo s H.transient.val H.transient.val ∧ MapsTo s H.permanent.val H.permanent.val := by
  have ki (n : ℕ) : MapsTo s (H.kernels n).val (H.kernels n).val := by
    induction n with
    | zero =>
      rintro _ (h : _ ∈ ({0} : Set (I → Space S)))
      exact (congrArg s (show _ = 0 from h)).trans s.map_zero
    | succ n ih =>
      intro v hv
      rw [kernels_succ,mem_preimage,← comm]
      exact ih hv
  have im (n : ℕ) : MapsTo s (H.images n).val (H.images n).val := by
    induction n with
    | zero => exact fun _ _ => mem_univ _
    | succ n ih =>
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨s x,ih hx,(comm x).symm⟩
  have pp := pre H.transient.named
  have h := (Cell.continuous_contact pp).up H.kernels H.increasing
  have ef : rank (H.transient.val ∩ s ⁻¹' H.transient.val) = rank H.transient.val :=
    tendsto_nhds_unique_of_eventuallyEq h H.kernels_limit (Eventually.of_forall fun n =>
      congrArg rank (inter_eq_self_of_subset_left (fun _ hx =>
        (show H.kernels n ≤ H.transient from le_iSup _ n) (ki n hx))))
  have eq : H.transient.val ∩ s ⁻¹' H.transient.val = H.transient.val := by
    by_contra ne
    exact (strict (cap H.transient.named pp) H.transient.named inter_subset_left ne).ne ef
  refine ⟨fun _ hx => (eq.symm.subset hx).2,?_⟩
  intro v hv
  change ∀ y : range H.images, s v ∈ y.val.val
  rintro ⟨_,n,rfl⟩
  exact im n ((show H.permanent ≤ H.images n from iInf_le _ n) hv)

end Graviterra.ColumnMinimum.Iteration

#print axioms Graviterra.ColumnMinimum.Iteration.excess
#print axioms Graviterra.ColumnMinimum.Iteration.decay
#print axioms Graviterra.ColumnMinimum.Iteration.simultaneous
