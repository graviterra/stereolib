import TetraStereo.Gaussian.PrimaryWires

/-!
# Graviterra — pasting linear relations without increasing probe count

One relation on the h inputs, h answers and visible output is sufficient.
Take the meet of the inverse images of the local relations under their
event projections. A witness for any one event extends by zero, so the
output projected to that event is exactly the local projected output.
No surjectivity onto an infinite product is required.
-/

noncomputable section
namespace Graviterra.Primary.Wire
open LinearMap
variable {K P V I : Type*} [Field K] [AddCommGroup P] [Module K P]
  [AddCommGroup V] [Module K V] {h : ℕ}

abbrev Bundle (h : ℕ) (P V : Type*) := ((Fin h → P) × (Fin h → P)) × V
abbrev Relation (K P V : Type*) [Field K] [AddCommGroup P] [Module K P]
    [AddCommGroup V] [Module K V] (h : ℕ) := Submodule K (Bundle h P V)

def ask (A : Module.End K P) : ((Fin h → P) × V) →ₗ[K] Bundle h P V :=
  let fst := LinearMap.fst K (Fin h → P) V
  (fst.prod ((probe A).comp fst)).prod (LinearMap.snd K _ _)

def run (D : Relation K P V h) (A : Module.End K P) :=
  (D.comap (ask A)).map (LinearMap.snd K _ _)

theorem mem_run {D : Relation K P V h} {A : Module.End K P} {y : V} :
    y ∈ run D A ↔ ∃ x : Fin h → P, ((x,probe A x),y) ∈ D := by
  constructor
  · rintro ⟨⟨x,z⟩,hx,hy⟩
    change z = y at hy
    subst z
    exact ⟨x,hx⟩
  rintro ⟨x,hx⟩
  exact ⟨(x,y),hx,rfl⟩

section
variable [Fintype I] (W : I → Wire K V) {J : Submodule K (Fin h → P)}
  (e : domain W ≃ₗ[K] J)

def relation : Relation K P V h :=
  LinearMap.range ((J.subtype.prod (oldCompare W e)).prod (oldRead W e))

theorem run_relation (A : Module.End K P) : run (relation W e) A = packed W e A := by
  ext y
  rw [mem_run]
  constructor
  · rintro ⟨x,z,hz⟩
    change ((z.val,oldCompare W e z),oldRead W e z) = ((x,probe A x),y) at hz
    obtain ⟨hxy,hr⟩ := Prod.mk.inj hz
    obtain ⟨rfl,he⟩ := Prod.mk.inj hxy
    exact ⟨z,mem_ker.mpr (sub_eq_zero.mpr he.symm),hr⟩
  rintro ⟨z,hz,rfl⟩
  refine ⟨z.val,z,?_⟩
  have eq : probe A z.val = oldCompare W e z := sub_eq_zero.mp (mem_ker.mp hz)
  rw [eq]
  rfl

end

structure Events (K P V I : Type*) [Field K] [AddCommGroup P] [Module K P]
    [AddCommGroup V] [Module K V] (h : ℕ) where
  p : I → Module.End K (Fin h → P)
  q : I → Module.End K V
  pp : ∀ i x, p i (p i x) = p i x
  qq : ∀ i x, q i (q i x) = q i x
  px : ∀ {i j}, i ≠ j → ∀ x, p i (p j x) = 0
  qx : ∀ {i j}, i ≠ j → ∀ x, q i (q j x) = 0
  separates : ∀ y, (∀ i, q i y = 0) → y = 0

namespace Events
variable (E : Events K P V I h) (D : I → Relation K P V h)

def observe (i : I) : Module.End K (Bundle h P V) :=
  ((E.p i).prodMap (E.p i)).prodMap (E.q i)

def paste : Relation K P V h := ⨅ i, (D i).comap (E.observe i)

def commutes (A : Module.End K P) :=
  ∀ i (x : Fin h → P), E.p i (probe A x) = probe A (E.p i x)

def stable := ∀ i z, z ∈ D i → E.observe i z ∈ D i

theorem mem_paste {z : Bundle h P V} :
    z ∈ E.paste D ↔ ∀ i, E.observe i z ∈ D i := by
  simp only [paste,Submodule.mem_iInf,Submodule.mem_comap]

theorem project {A : Module.End K P} (act : E.commutes A) (ok : E.stable D) (i : I) :
    (run (E.paste D) A).map (E.q i) = (run (D i) A).map (E.q i) := by
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx⟩ := mem_run.mp hy
    have h := (E.mem_paste D).mp hx i
    change ((E.p i x,E.p i (probe A x)),E.q i y) ∈ D i at h
    rw [act] at h
    exact ⟨E.q i y,mem_run.mpr ⟨_,h⟩,E.qq i y⟩
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨x,hx⟩ := mem_run.mp hy
  refine ⟨E.q i y,mem_run.mpr ⟨E.p i x,(E.mem_paste D).mpr ?_⟩,E.qq i y⟩
  intro j
  change ((E.p j (E.p i x),E.p j (probe A (E.p i x))),E.q j (E.q i y)) ∈ D j
  rw [← act]
  by_cases hji : j = i
  · subst j
    rw [E.pp,E.pp,E.qq]
    exact ok i _ hx
  rw [E.px hji,E.px hji,E.qx hji]
  exact Submodule.zero_mem _

theorem vanishes {A : Module.End K P} (act : E.commutes A) (ok : E.stable D)
    (zero : ∀ i, run (D i) A = ⊥) : run (E.paste D) A = ⊥ := by
  apply bot_unique
  intro y hy
  apply E.separates y
  intro i
  have h : E.q i y ∈ (run (E.paste D) A).map (E.q i) := ⟨y,hy,rfl⟩
  simpa only [E.project D act ok i,zero,Submodule.map_bot,Submodule.mem_bot] using h

end Events
end Graviterra.Primary.Wire

#print axioms Graviterra.Primary.Wire.run_relation
#print axioms Graviterra.Primary.Wire.Events.project
#print axioms Graviterra.Primary.Wire.Events.vanishes
