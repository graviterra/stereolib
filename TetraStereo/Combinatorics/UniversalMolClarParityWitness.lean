import TetraStereo.Combinatorics.UniversalMolClarParityBuffer

/-! # What a nonzero cubical weight detects

A background vertex has no positive output coordinate. Every
other color present in the same tile gives a witness that the
corresponding coordinate there is small. For a top tile this
forces proximity to the zero. On a boundary facet it forces
proximity to the omitted ray.
-/
namespace TetraStereo.Clar.Parity
open Finset Metric
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {a b y : Space ι} {h j : ι} {F : Space ι → Space ι}
  {p x : Node ι} {N : ℕ} {δ ε r : ℝ} {S : Finset ι} {L J : List ι}

variable (M : Mesh a b F N δ ε)
include M

theorem Mesh.witness (all : ∀ i, i ∈ J) (m : InGrid N S p)
    (k : weight (tint a b N F J) L S p ≠ 0) :
    ∃ x, Vertex S p x ∧ (∀ i, F (sample a b N x) i ≤ 0) ∧
      ∀ i ∈ L, ‖F (sample a b N x) i‖ < ε := by
  obtain ⟨x,v,n⟩ := full k none (background _)
  have z (i) : F (sample a b N x) i ≤ 0 := not_lt.mp (pick_none n i (all i))
  refine ⟨x,v,z,?_⟩
  intro i hi
  obtain ⟨u,w,e⟩ := full k _ ((foreground ..).mpr hi)
  have t : 0 < F (sample a b N u) i := (pick_some e).2
  have d := M.uniform _ (sample_mem M.order M.positive (m.vertex v))
    _ (sample_mem M.order M.positive (m.vertex w))
    ((v.tile M.order).close (w.tile M.order) M.radius M.narrow)
  rw [dist_eq_norm,pi_norm_lt_iff M.error] at d
  have g := d i
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt] at g
  rw [Real.norm_eq_abs,abs_lt]
  constructor <;> linarith [z i,M.error]

theorem Mesh.side (all : ∀ i, i ∈ j :: L) (m : InGrid N S p)
    (sep : ∀ z ∈ Set.Icc a b, ‖foot j (F z)‖ < ε → Safe a b h z)
    (bad : ∀ x, Vertex S p x → ¬Safe a b h (sample a b N x)) :
    weight (tint a b N F (j :: L)) L S p = 0 := by
  by_contra n
  obtain ⟨x,v,t,e⟩ := M.witness all m n
  apply bad x v
  apply sep _ (sample_mem M.order M.positive (m.vertex v))
  rw [pi_norm_lt_iff M.error]
  intro i
  by_cases k : i = j
  · simp only [foot,if_pos k,max_eq_left (t i),norm_zero]
    exact M.error
  rw [foot,if_neg k]
  exact e i ((List.mem_cons.mp (all i)).resolve_left k)

theorem Mesh.cross (all : ∀ i, i ∈ J) (m : InGrid N univ p)
    (q : δ < r / 2) (near : ∀ z ∈ Set.Icc a b, ‖F z‖ < ε → dist z y < r / 2)
    (straight : ∀ z, dist z y < r → F z = z - y)
    (k : weight (tint a b N F J) J univ p ≠ 0) : Cross a b y N p := by
  obtain ⟨x,v,t,e⟩ := M.witness all m k
  have bound := (pi_norm_lt_iff M.error).mpr (fun i => e i (all i))
  have close := near _ (sample_mem M.order M.positive (m.vertex v)) bound
  have exact_map (u) (w : Vertex univ p u) :
      F (sample a b N u) = sample a b N u - y := by
    have a1 := (w.tile M.order).close (v.tile M.order) M.radius M.narrow
    apply straight
    exact (dist_triangle _ _ _).trans_lt (show dist _ (sample a b N x) + dist _ y < r by linarith)
  intro i
  have low := t i
  rw [exact_map x v,Pi.sub_apply,sub_nonpos] at low
  refine ⟨((v.tile M.order) i).1.trans low,?_⟩
  obtain ⟨u,w,top⟩ := full k _ ((foreground ..).mpr (all i))
  have g : 0 < F (sample a b N u) i := (pick_some top).2
  rw [exact_map u w,Pi.sub_apply,sub_pos] at g
  exact g.trans_le ((w.tile M.order) i).2

assert_kernel_only Mesh.cross
assert_kernel_only Mesh.side
end
end TetraStereo.Clar.Parity
