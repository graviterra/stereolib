import TetraStereo.Gaussian.PrimaryChain

/-!
# Graviterra — combining companion tests in a single system

A finite family of independent companion comparisons can be solved
simultaneously. Given an old equivariant embedding of the input space
into h wires, there is a single old comparison and a single readout on
the packed input, with output exactly the sum of the separate readouts.
The embedding is the geometric rank-comparison input.
-/

noncomputable section
namespace Graviterra.Primary
open LinearMap Companion Chain

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

structure Wire (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  n : ℕ
  p : Polynomial K
  space : Submodule K V

namespace Wire

def value (W : Wire K V) (T : Module.End K V) :=
  (box W.space W.n ⊓ ker (diagonal T W.n - shift W.p W.n)).map (LinearMap.proj 0)

variable (W : I → Wire K V)
abbrev source := (i : I) → Vec (W i).n V

def domain : Submodule K (source W) :=
  Submodule.pi Set.univ fun i => box (W i).space (W i).n

def test (T : Module.End K V) : Module.End K (source W) :=
  LinearMap.pi fun i => (diagonal T (W i).n).comp (LinearMap.proj i)

def compare : Module.End K (source W) :=
  LinearMap.pi fun i => (shift (W i).p (W i).n).comp (LinearMap.proj i)

theorem comparison_closed (x : source W) (hx : x ∈ domain W) :
    compare W x ∈ domain W :=
  Submodule.mem_pi.mpr fun i h => shift_in (Submodule.mem_pi.mp hx i h) _

theorem test_closed (T : Module.End K V) (stable : ∀ i x, x ∈ (W i).space → T x ∈ (W i).space)
    (x : source W) (hx : x ∈ domain W) : test W T x ∈ domain W :=
  Submodule.mem_pi.mpr fun i h =>
    mem_box.mpr fun j => stable i _ (mem_box.mp (Submodule.mem_pi.mp hx i h) j)

theorem component (T : Module.End K V) (x : source W) :
    x ∈ domain W ⊓ ker (test W T - compare W) ↔
      ∀ i, x i ∈ box (W i).space (W i).n ⊓
        ker (diagonal T (W i).n - shift (W i).p (W i).n) := by
  constructor
  · intro h i
    exact ⟨Submodule.mem_pi.mp h.1 i (Set.mem_univ _),
      mem_ker.mpr (congrFun (mem_ker.mp h.2) i)⟩
  intro h
  exact ⟨Submodule.mem_pi.mpr (fun i _ => (h i).1),
    mem_ker.mpr (funext fun i => mem_ker.mp (h i).2)⟩

variable [Fintype I]

def read : source W →ₗ[K] V :=
  ∑ i : I, (LinearMap.proj 0 : Vec (W i).n V →ₗ[K] V).comp
    (LinearMap.proj i : source W →ₗ[K] Vec (W i).n V)

theorem read_apply (x : source W) : read W x = ∑ i, x i 0 := by
  simp only [read,LinearMap.sum_apply,comp_apply,proj_apply]

theorem aggregate (T : Module.End K V) :
    (domain W ⊓ ker (test W T - compare W)).map (read W) = ⨆ i, (W i).value T := by
  classical
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [read_apply]
    apply Submodule.sum_mem
    intro i _
    exact (le_iSup (fun j => (W j).value T) i) ⟨x i,(component W T x).mp hx i,rfl⟩
  apply iSup_le
  intro i
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨Pi.single i x,(component W T _).mpr ?_,?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      simpa only [Pi.single_eq_same] using hx
    rw [Pi.single_eq_of_ne h]
    exact Submodule.zero_mem _
  rw [read_apply,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,proj_apply]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    rfl
  exact fun h => (h (Finset.mem_univ _)).elim

variable {P : Type*} [AddCommGroup P] [Module K P] {h : ℕ}
  {J : Submodule K (Fin h → P)} (e : domain W ≃ₗ[K] J)

def probe (A : Module.End K P) : Module.End K (Fin h → P) :=
  LinearMap.pi fun _i => A.comp (LinearMap.proj _i)

def oldCompare : J →ₗ[K] (Fin h → P) :=
  J.subtype.comp (e.toLinearMap.comp
    (((compare W).restrict (comparison_closed W)).comp e.symm.toLinearMap))

def oldRead : J →ₗ[K] V :=
  (read W).comp ((domain W).subtype.comp e.symm.toLinearMap)

/-- A test making exactly h simultaneous calls to A. -/
def packed (A : Module.End K P) :=
  (ker ((probe A).comp J.subtype - oldCompare W e)).map (oldRead W e)

theorem packed_eq (A : Module.End K P) (T : Module.End K V)
    (stable : ∀ i x, x ∈ (W i).space → T x ∈ (W i).space)
    (act : ∀ x : domain W,
      probe A (e x).val = (e ((test W T).restrict (test_closed W T stable) x)).val) :
    packed W e A = ⨆ i, (W i).value T := by
  rw [← aggregate W T]
  have eqn (x : domain W) : e x ∈ ker ((probe A).comp J.subtype - oldCompare W e) ↔
      x.val ∈ ker (test W T - compare W) := by
    rw [mem_ker,sub_apply,sub_eq_zero,comp_apply,Submodule.subtype_apply,act,
      mem_ker,sub_apply,sub_eq_zero]
    change _ = (e (((compare W).restrict (comparison_closed W)) (e.symm (e x)))).val ↔ _
    rw [LinearEquiv.symm_apply_apply,Subtype.val_inj,e.injective.eq_iff]
    exact Subtype.ext_iff
  have out (x : domain W) : oldRead W e (e x) = read W x.val := by
    change read W (e.symm (e x)).val = _
    rw [LinearEquiv.symm_apply_apply]
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x.val,⟨x.property,(eqn x).mp hy⟩,(out x).symm⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨e ⟨x,hx.1⟩,(eqn _).mpr hx.2,out _⟩

end Wire
end Graviterra.Primary

#print axioms Graviterra.Primary.Wire.aggregate
#print axioms Graviterra.Primary.Wire.packed_eq
