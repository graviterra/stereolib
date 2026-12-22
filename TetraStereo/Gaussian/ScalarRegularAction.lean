import TetraStereo.Gaussian.ScalarBinary
import TetraStereo.Gaussian.ScalarCatalogue
import TetraStereo.Gaussian.ShearRelabel

/-!
# Graviterra — the regular action and covariant cuts

On function values use the left regular action of the binary frame group.
Any family of adapted tests on an input set acquires exact covariance by
using h⁻¹ acting on the input in the h component. The exchange commutes
with this action. The same argument covers contragredient input actions.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Hat Shear ScalarTerms ScalarTable
variable {G : Type} [Group G] [Fintype G] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop)

def left (g : G) := relabel u hu (fun h => g⁻¹ * h)

theorem left_one : left u hu (1 : G) = 1 := by
  unfold left
  simp only [inv_one,one_mul]
  exact relabel_id u hu

theorem left_mul (g h : G) : left u hu (g*h) = left u hu g * left u hu h := by
  unfold left
  rw [relabel_comp]
  apply congrArg
  funext i
  simp [mul_assoc]

theorem left_inv (g : G) (v : V G u hu) : left u hu g (left u hu g⁻¹ v) = v := by
  change (left u hu g * left u hu g⁻¹) v = v
  rw [← left_mul,mul_inv_cancel,left_one]
  rfl

theorem left_bijective (g : G) : Bijective (left u hu g) :=
  bijective_iff_has_inverse.mpr ⟨left u hu g⁻¹,by
    intro v
    simpa only [inv_inv] using left_inv u hu g⁻¹ v,left_inv u hu g⟩

variable {E : Type} [MulAction G E]
  (B : (n : ℕ) → E → Frame (depth n)) (p : ℕ → E → Test)

def chart (x : E) : Frames G := fun n h => B n (h⁻¹ • x)
def readings (x : E) : Tests G := fun n h => p n (h⁻¹ • x)

def flag (x : E) := un (testLabel (chart (G := G) B x) (readings p x) Unit u hu)

theorem left_mem (g : G) (x : E) (v : V G u hu) (hv : v ∈ flag u hu B p x) :
    left u hu g v ∈ flag u hu B p (g • x) := by
  obtain ⟨f,hf,e⟩ := hv
  have eq := congrFun e ()
  refine ⟨fun n w _ i => f n w () (g⁻¹*i),?_,?_⟩
  · intro n w _ i
    have h := hf n w () (g⁻¹ * i)
    have he : (g⁻¹ * i)⁻¹ • x = i⁻¹ • (g • x) := by rw [mul_inv_rev,inv_inv,mul_smul]
    change f n w () (g⁻¹ * i) ∈
      (tested (chart (G := G) B x) (readings p x) n (g⁻¹ * i)).upper at h
    change f n w () (g⁻¹ * i) ∈
      (tested (chart (G := G) B (g • x)) (readings p (g • x)) n i).upper
    simpa only [tested,chart,readings,he] using h
  funext _
  exact congrArg (left u hu g) eq

theorem covariance (g : G) (x : E) :
    left u hu g '' flag u hu B p x = flag u hu B p (g • x) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact left_mem u hu B p g x v hv
  intro v hv
  exact ⟨_,by simpa only [inv_smul_smul] using left_mem u hu B p g⁻¹ _ v hv,left_inv u hu g v⟩

variable [Module ℚ (V G u hu)] {c : Dyadic.Field2} {J : V G u hu ≃ₗ[ℚ] V G u hu}

theorem Witness.left_commute (h : Witness u hu (codes G) c J) (g : G) (v : V G u hu) :
    J (left u hu g v) = left u hu g (J v) :=
  h.frames (fun i => some (g⁻¹ * i)) v

theorem Witness.flags (h : Witness u hu (codes G) c J) (x : E) :
    J '' flag u hu B p x = flag u hu B p x := by
  have hmem (v) : v ∈ flag u hu B p x ↔ J v ∈ flag u hu B p x :=
    h.fixed (has_test u hu (chart (G := G) B x) (readings p x)) (fun _ => v)
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨v,hv,rfl⟩
    exact (hmem _).mp hv
  exact fun v hv => ⟨_,(hmem _).mp hv,h.twice v⟩

#print axioms left_mul
#print axioms left_bijective
#print axioms covariance
#print axioms Witness.left_commute
#print axioms Witness.flags

end Graviterra.Gaussian
end
