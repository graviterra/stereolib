import TetraStereo.Combinatorics.UniversalOrbitHingeFourLocal

/-!
# The sharp three-edge threshold for a marked four-ring

A bypass is possible exactly when at least three of the four edge
tolerances are positive. The same criterion holds inside every
neighbourhood of a fixed regular tetrahedron. This is a local
construction and a global obstruction.

The permutation is permitted at endpoint comparison. For asymmetric
edge windows it need not act on the entire feasible domain.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
open HexagonStrip UniversalStereo
open scoped InnerProductSpace
noncomputable section

open HexagonCage

variable {p q : Fin 4 → V} {a b : ℝ}

open Filter Set
open scoped Topology

variable {e : Width}

private theorem plan (h : e.Three) :
    ∃ f : ℝ × ℝ → Row, Continuous f ∧ f (0,0) = 0 ∧
      (∀ v, held e (f v)) ∧ (∀ v, v ≠ (0,0) → different (f v)) ∧
      ∀ r, f (-r,0) = exchange (f (r,0)) := by
  have nonzero (v : ℝ × ℝ) (n : v ≠ (0,0)) :
      v.1 ≠ -v.1 ∨ v.2 ≠ 0 := by
    by_contra! g
    exact n (Prod.ext (by dsimp; linarith only [g.1]) g.2)
  rcases h with ⟨a,b,c|d⟩|⟨c,d,a|b⟩
  · exact ⟨fun v => (v.1,-v.1,v.2,0),by fun_prop,by simp,
      fun _ => ⟨.inl a,.inl b,.inl c,.inr rfl⟩,nonzero,fun _ => by simp [exchange]⟩
  · exact ⟨fun v => (v.1,-v.1,0,v.2),by fun_prop,by simp,
      fun _ => ⟨.inl a,.inl b,.inr rfl,.inl d⟩,
      fun v n => (nonzero v n).imp_right Ne.symm,fun _ => by simp [exchange]⟩
  · exact ⟨fun v => (v.2,0,v.1,-v.1),by fun_prop,by simp,
      fun _ => ⟨.inl a,.inr rfl,.inl c,.inl d⟩,
      fun v n => (nonzero v n).symm,fun _ => by simp [exchange]⟩
  exact ⟨fun v => (0,v.2,v.1,-v.1),by fun_prop,by simp,
    fun _ => ⟨.inr rfl,.inl b,.inl c,.inl d⟩,
    fun v n => (nonzero v n).symm.imp_left Ne.symm,fun _ => by simp [exchange]⟩

theorem sufficient (v : e.Valid) (h : e.Three) (S : Set Config)
    (openAt : S ∈ 𝓝 (chart (0,0))) :
    ∃ ρ, Mirror.bypass mark (room e ∩ S) ρ := by
  obtain ⟨f,cf,f0,quiet,nonzero,flip⟩ := plan h
  have near : ∀ᶠ t in 𝓝 (0,0), Ready (f t) ∧ encode (lift (f t)) ∈ room e ∩ S := by
    have tend : Tendsto f (𝓝 (0,0)) (𝓝 0) := f0 ▸ cf.continuousAt.tendsto (x := (0,0))
    exact (tend.eventually (local_room v S openAt)).mono fun t ht => ht (quiet t)
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp near
  let r := δ/2
  let row := f ∘ turn r
  have fits (t) : Ready (row t) ∧ encode (lift (row t)) ∈ room e ∩ S :=
    sub (turn_small hδ t)
  have c : Continuous row := cf.comp (by unfold turn; fun_prop)
  have eq : row 1 = exchange (row 0) := by
    norm_num [row,turn]
    exact flip r
  refine ⟨encode (lift (row 0)),encode (lift (row 1)),?_,
    ⟨⟨_,continuous_encoded.comp c⟩,rfl,rfl⟩,fun t => ?_⟩
  · rw [eq]
    exact (fits 0).1.endpoint
  exact ⟨(fits t).2,(fits t).1.chiral (nonzero _ (turn_nonzero (half_pos hδ) t))⟩

theorem threshold_local (v : e.Valid) (S : Set Config) (h : S ∈ 𝓝 (chart (0,0))) :
    (∃ ρ, Mirror.bypass mark (room e ∩ S) ρ) ↔ e.Three := by
  refine ⟨?_,fun g => sufficient v g S h⟩
  rintro ⟨ρ,σ,w,γ⟩
  exact necessary (ρ := ρ) ⟨σ,w,γ.mono fun _ k => ⟨k.1.1,k.2⟩⟩

theorem threshold (v : e.Valid) : (∃ ρ, Mirror.bypass mark (room e) ρ) ↔ e.Three := by
  simpa using threshold_local v univ univ_mem

assert_kernel_only sufficient
assert_kernel_only threshold_local
assert_kernel_only threshold
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
