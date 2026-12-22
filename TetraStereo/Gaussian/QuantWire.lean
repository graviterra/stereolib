import TetraStereo.Gaussian.ScalarPacking
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Module.Torsion.Field

/-!
# Graviterra — a single label for extremal rational approximants

We keep the ambient space fixed. The same old relation with h wires produces
both constructions of DEGREE §4, according to the choice of free summands.
Its definition does not use the scalar to be substituted. The rank profile
and oldness of the input data are separate geometric requirements.
-/

noncomputable section
namespace Graviterra.Quant
open ScalarPacking Function

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {d h : ℕ}

abbrev Label (K W : Type*) [Field K] [AddCommGroup W] [Module K W] (h : ℕ) :=
  Submodule K ((W × W) × ((Fin h → W) × (Fin h → W)))

/-- Impose precisely the h scalar wires, retaining the visible pair. -/
def response (L : Label K W h) (t : K) : Submodule K (W × W) where
  carrier := {v | ∃ e, (v,e,t • e) ∈ L}
  zero_mem' := ⟨0, by rw [smul_zero]; exact L.zero_mem⟩
  add_mem' := by
    rintro v w ⟨e,he⟩ ⟨f,hf⟩
    exact ⟨e+f, by rw [smul_add]; exact L.add_mem he hf⟩
  smul_mem' := by
    rintro c v ⟨e,he⟩
    exact ⟨c • e, by rw [smul_comm t c]; exact L.smul_mem c he⟩

/-- Restriction of a scalar graph to a subspace. -/
def ray (a : K) (E : Submodule K W) : Submodule K (W × W) where
  carrier := {v | v.1 ∈ E ∧ v.2 = a • v.1}
  zero_mem' := ⟨E.zero_mem, (smul_zero _).symm⟩
  add_mem' := by
    rintro v w ⟨hv,h⟩ ⟨hw,g⟩
    exact ⟨E.add_mem hv hw, by rw [Prod.snd_add, Prod.fst_add, h, g, smul_add]⟩
  smul_mem' := by
    rintro c v ⟨hv,h⟩
    exact ⟨E.smul_mem c hv, by rw [Prod.smul_snd, Prod.smul_fst, h, smul_comm]⟩

/-- Agreement with a slope, measured in input space. -/
def slice (a : K) (R : Submodule K (W × W)) : Submodule K W :=
  R.comap ((LinearMap.id : Module.End K W).prod (a • LinearMap.id))

theorem mem_slice (a : K) (R : Submodule K (W × W)) (x : W) :
    x ∈ slice a R ↔ (x,a • x) ∈ R := Iff.rfl

theorem slice_ray_square (a : K) (E F : Submodule K W) :
    slice a (ray a E ⊔ F.prod F) = E ⊔ F := by
  ext x
  rw [mem_slice, Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨v,hv,w,hw,he⟩
    exact ⟨v.1,hv.1,w.1,hw.1,congrArg Prod.fst he⟩
  · rintro ⟨v,hv,w,hw,rfl⟩
    exact ⟨(v,a • v),⟨hv,rfl⟩,(w,a • w),⟨hw,F.smul_mem _ hw⟩,Prod.ext rfl (smul_add ..).symm⟩

theorem ray_disjoint (a : K) {E F G : Submodule K W} (hEF : Disjoint E F) :
    Disjoint (ray a E) (F.prod G) := by
  refine Submodule.disjoint_def.mpr ?_
  rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨hf,_⟩
  have hz : x = 0 := Submodule.disjoint_def.mp hEF x hx hf
  exact Prod.ext hz (hy.trans (by change a • x = (0 : W); rw [hz,smul_zero]))

theorem ray_complement (a : K) {E F : Submodule K W} (c : IsCompl E F) :
    ray a E ⊔ F.prod ⊥ = (a • Submodule.IsCompl.projection c).graph := by
  ext ⟨x,y⟩
  rw [Submodule.mem_sup]
  change _ ↔ y = a • Submodule.IsCompl.projection c x
  constructor
  · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,⟨w,z⟩,⟨hw,hz⟩,he⟩
    have hx : u+w = x := congrArg Prod.fst he
    have hy : v+z = y := congrArg Prod.snd he
    change v = a • u at hv
    change z = 0 at hz
    rw [← hx, ← hy, hv, hz, add_zero, map_add, (Submodule.IsCompl.projection_eq_self_iff c _).mpr hu,
      (Submodule.IsCompl.projection_apply_eq_zero_iff c).mpr hw, add_zero]
  · rintro rfl
    exact ⟨(Submodule.IsCompl.projection c x, a • Submodule.IsCompl.projection c x),⟨Submodule.IsCompl.projection_apply_mem c x,rfl⟩,
      (Submodule.IsCompl.projection c.symm x,0),⟨Submodule.IsCompl.projection_apply_mem c.symm x,Submodule.zero_mem _⟩,
      Prod.ext (Submodule.IsCompl.projection_add_projection_eq_self c x) (add_zero _)⟩

theorem slice_projection {a : K} (ha : a ≠ 0) {E F : Submodule K W} (c : IsCompl E F) :
    slice a (a • Submodule.IsCompl.projection c).graph = E := by
  ext x
  change a • x = a • Submodule.IsCompl.projection c x ↔ x ∈ E
  rw [smul_right_inj ha, eq_comm, Submodule.IsCompl.projection_eq_self_iff c]

variable (E F G : Submodule K W)
  (enc : (Fin d → E) →ₗ[K] (Fin h → W)) (p q : Fin (d+1) → K)

private def evaluate (b : Fin (d+1) → K) : (Fin (d+1) → E) →ₗ[K] W where
  toFun z := (ScalarPacking.read b z : E)
  map_add' u v := by simp [ScalarPacking.read, smul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    change (↑(ScalarPacking.read b (c • u)) : W) = c • (↑(ScalarPacking.read b u) : W)
    have hread : ScalarPacking.read b (c • u) = c • ScalarPacking.read b u := by
      simp only [ScalarPacking.read, Pi.smul_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm ..
    rw [hread]
    rfl

/-- A linear image built from the encoder and two old coefficient lists.
The last two components of the source supply the free rectangle. -/
def packedMap : ((Fin (d+1) → E) × F × G) →ₗ[K]
    ((W × W) × ((Fin h → W) × (Fin h → W))) where
  toFun z := ((evaluate E q z.1 + z.2.1, evaluate E p z.1 + z.2.2),
    enc (fun j => z.1 j.castSucc), enc (fun j => z.1 j.succ))
  map_add' x y := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · simp [add_add_add_comm]
    · simp [add_add_add_comm]
    · exact enc.map_add (fun j => x.1 j.castSucc) (fun j => y.1 j.castSucc)
    · exact enc.map_add (fun j => x.1 j.succ) (fun j => y.1 j.succ)
  map_smul' c x := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · simp [smul_add]
    · simp [smul_add]
    · exact enc.map_smul c (fun j => x.1 j.castSucc)
    · exact enc.map_smul c (fun j => x.1 j.succ)

def packedLabel : Label K W h := LinearMap.range (packedMap E F G enc p q)

/-- The one old label realizes a partial graph plus an arbitrary free rectangle. -/
theorem response_packed (hinj : Injective enc) (t : K) (hq : value q t ≠ 0) :
    response (packedLabel E F G enc p q) t =
      ray (value p t / value q t) E ⊔ F.prod G := by
  ext ⟨x,y⟩
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨e,⟨z,u,v⟩,he⟩
    have h1 : enc (fun j => z j.castSucc) = e := congrArg (fun a => a.2.1) he
    have h2 : enc (fun j => z j.succ) = t • e := congrArg (fun a => a.2.2) he
    have hz : uses enc t z := fun i => congrFun (h2.trans (congrArg (t • ·) h1.symm)) i
    have hg := (packed enc t p q hinj hq (ScalarPacking.read q z) (ScalarPacking.read p z)).mp ⟨z,hz,rfl,rfl⟩
    exact ⟨(evaluate E q z, evaluate E p z), ⟨(ScalarPacking.read q z).property,congrArg Subtype.val hg⟩,
      (u,v), ⟨u.property,v.property⟩, congrArg Prod.fst he⟩
  · rintro ⟨⟨x',y'⟩,⟨hx,hy⟩,⟨u,v⟩,⟨hu,hv⟩,he⟩
    let w : E := ⟨x',hx⟩
    obtain ⟨z,hz,hx',hy'⟩ := (packed enc t p q hinj hq w
      ((value p t / value q t) • w)).mpr rfl
    refine ⟨enc (fun j => z j.castSucc), ⟨z,⟨u,hu⟩,⟨v,hv⟩⟩, Prod.ext ?_ (Prod.ext rfl (funext hz))⟩
    have ex : evaluate E q z = x' := congrArg Subtype.val hx'.symm
    have ey : evaluate E p z = y' := (congrArg Subtype.val hy'.symm).trans hy.symm
    change (evaluate E q z + u, evaluate E p z + v) = (x,y)
    rw [ex,ey]
    exact he

#print axioms response_packed
#print axioms slice_ray_square
#print axioms ray_disjoint
#print axioms ray_complement
#print axioms slice_projection

end Graviterra.Quant
end
