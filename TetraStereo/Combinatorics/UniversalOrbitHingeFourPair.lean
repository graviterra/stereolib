import TetraStereo.Combinatorics.UniversalOrbitHingeFourSolve

/-!
# A pair of polynomial handedness coordinates detects every chiral pose

The polynomials are fixed independently of the length windows.
Their common zero set is the entire achiral locus. Either is allowed
to vanish on chiral configurations. When the bypass obstruction is
present, no single continuous marked pseudoscalar avoids all such zeros.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
open HexagonStrip UniversalStereo
open scoped InnerProductSpace
noncomputable section

open HexagonCage

variable {p q : Fin 4 → V} {a b : ℝ}

open Mirror
variable {e : Width} {ρ σ : Config}
open Set Filter
open scoped Topology

theorem pair_zero_iff (ρ : Config) :
    product 1 ρ = 0 ∧ product 3 ρ = 0 ↔ ¬ Chiral mark ρ := by
  constructor
  · rintro ⟨a,b⟩ c
    have d := vol_ne c
    exact (nonzero c).elim (fun h => mul_ne_zero d h a) (fun h => mul_ne_zero d h b)
  intro h
  rcases (achiral_iff (p := decode ρ)).mp h with f|f
  · have e : vol ρ = 0 := f
    simp [product,e]
  simp [product,defect,f.1,f.2]

def Width.Some (e : Width) := 0 < e.a ∨ 0 < e.b ∨ 0 < e.c ∨ 0 < e.d

private theorem move (h : e.Some) :
    ∃ f : ℝ → Row, Continuous f ∧ f 0 = 0 ∧
      (∀ t, held e (f t)) ∧ ∀ t, 0 < t → different (f t) := by
  rcases h with a|b|c|d
  · exact ⟨fun t => (t,0,0,0),by fun_prop,rfl,fun _ => ⟨.inl a,.inr rfl,.inr rfl,.inr rfl⟩,
      fun _ ht => .inl ht.ne'⟩
  · exact ⟨fun t => (0,t,0,0),by fun_prop,rfl,fun _ => ⟨.inr rfl,.inl b,.inr rfl,.inr rfl⟩,
      fun _ ht => .inl ht.ne⟩
  · exact ⟨fun t => (0,0,t,0),by fun_prop,rfl,fun _ => ⟨.inr rfl,.inr rfl,.inl c,.inr rfl⟩,
      fun _ ht => .inr ht.ne'⟩
  exact ⟨fun t => (0,0,0,t),by fun_prop,rfl,fun _ => ⟨.inr rfl,.inr rfl,.inr rfl,.inl d⟩,
    fun _ ht => .inr ht.ne⟩

theorem locus_nonempty (e : Width) :
    (locus mark (room e)).Nonempty ↔ e.Valid ∧ e.Some := by
  constructor
  · rintro ⟨ρ,g,c⟩
    refine ⟨valid_of_mem g,?_⟩
    by_contra h
    unfold Width.Some at h
    push Not at h
    have pin {t : ℚ} {x : ℝ} (le : t ≤ 0) (v : |x-1| ≤ t) : x = 1 :=
      sub_eq_zero.mp (abs_nonpos_iff.mp (v.trans (by exact_mod_cast le)))
    obtain ⟨_,a,b,u,v⟩ := in_room.mp g
    have f : Balanced (decode ρ) := by
      simp [Balanced,pin h.1 a,pin h.2.1 b,pin h.2.2.1 u,pin h.2.2.2 v]
    exact achiral_iff.mpr (.inr f) c
  rintro ⟨valid,h⟩
  obtain ⟨f,c,z,quiet,d⟩ := move h
  have tend : Tendsto f (𝓝 0) (𝓝 0) := z ▸ c.continuousAt.tendsto (x := 0)
  have near := tend.eventually (local_room valid univ univ_mem)
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp near
  have mem : δ/2 ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  obtain ⟨r,u,_⟩ := sub mem (quiet _)
  exact ⟨_,u,r.chiral (d _ (half_pos hδ))⟩

/-- A list of signed channels with no common zero on the chiral domain. -/
def Supports (e : Width) (n : ℕ) :=
  ∃ f : Fin n → Config → ℝ, (∀ i, Pseudoscalar mark (locus mark (room e)) (f i)) ∧
    ∀ ρ ∈ locus mark (room e), ∃ i, f i ρ ≠ 0

theorem supports_zero (e : Width) : Supports e 0 ↔ ¬(e.Valid ∧ e.Some) := by
  rw [← locus_nonempty]
  constructor
  · rintro ⟨_,_,h⟩ ⟨ρ,g⟩
    obtain ⟨i,_⟩ := h ρ g
    exact Fin.elim0 i
  intro empty
  exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun _ h => (empty ⟨_,h⟩).elim⟩

theorem supports_one (e : Width) : Supports e 1 ↔ ¬(e.Valid ∧ e.Three) := by
  rw [← descriptor_iff]
  constructor
  · rintro ⟨f,h,n⟩
    refine ⟨f 0,h 0,fun x hx => ?_⟩
    obtain ⟨i,hi⟩ := n x hx
    rwa [Subsingleton.elim i 0] at hi
  rintro ⟨f,h,n⟩
  exact ⟨fun _ => f,fun _ => h,fun x hx => ⟨0,n x hx⟩⟩

theorem supports_two (e : Width) (k : ℕ) : Supports e (k+2) := by
  let f := fun i : Fin (k+2) => if i = 0 then product 1 else product 3
  refine ⟨f,fun i => ?_,fun x hx => ?_⟩
  · unfold f
    split
    · exact product_pseudoscalar e swap_one
    exact product_pseudoscalar e swap_three
  by_contra! h
  have a : product 1 x = 0 := by simpa [f] using h 0
  have b : product 3 x = 0 := by simpa [f] using h ⟨1,by omega⟩
  exact (pair_zero_iff x).mp ⟨a,b⟩ hx.2

assert_kernel_only pair_zero_iff
assert_kernel_only locus_nonempty
assert_kernel_only supports_zero
assert_kernel_only supports_one
assert_kernel_only supports_two
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
