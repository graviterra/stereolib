import TetraStereo.Combinatorics.UniversalBinaryStabilitySharp
import TetraStereo.Combinatorics.UniversalPackingNonacute
import TetraStereo.Combinatorics.UniversalPackingEvery

/-!
# A displacement certificate for every generic height order of a finite graph

The perturbations here are independent closed balls around the sites.
They are allowed to change edge lengths. Shared sites use a single
displacement in the whole drawing. The converse for equal incident
lengths follows by extending a three-site violation with zero elsewhere.
No claim is made that loss of obtuseness itself forces a bad order.
-/

namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonStrip Packing
open scoped InnerProductSpace
noncomputable section
variable {I : Type}

def SiteClearance (p : I → V) (r : ℝ) : Prop :=
  ∀ i j, i ≠ j → 2*r < ‖p i - p j‖

def BendCertificates (G : Net I) (p : I → V) (r : ℝ) : Prop :=
  ∀ i j k, G.edge i j → G.edge i k → j ≠ k → Certified (p j-p i) (p k-p i) r

def BendGaps (G : Net I) (p : I → V) (r : ℝ) : Prop :=
  ∀ i j k, G.edge i j → G.edge i k → j ≠ k →
    ‖(p j-p i)+(p k-p i)‖ + r*rate < ‖p j-p k‖

def EqualArms (G : Net I) (p : I → V) : Prop :=
  ∀ i j k, G.edge i j → G.edge i k → j ≠ k → ‖p j-p i‖ = ‖p k-p i‖

def Robust (G : Net I) (p : I → V) (r : ℝ) : Prop :=
  ∀ e : I → V, (∀ i, ‖e i‖ ≤ r) → Function.Injective (p+e) ∧ G.Obtuse (p+e)

variable {G : Net I} {p e : I → V} {r : ℝ}

theorem SiteClearance.injective (h : SiteClearance p r) (he : ∀ i, ‖e i‖ ≤ r) :
    Function.Injective (p+e) := by
  intro i j eq
  by_contra ne
  change p i + e i = p j + e j at eq
  have z : p i - p j = e j - e i := by rw [sub_eq_sub_iff_add_eq_add,eq,add_comm]
  have u := h i j ne
  rw [z] at u
  linarith only [u,norm_sub_le (e j) (e i),he i,he j]

theorem clearance_iff (hr : 0 ≤ r) :
    SiteClearance p r ↔ ∀ e : I → V, (∀ i, ‖e i‖ ≤ r) → Function.Injective (p+e) := by
  classical
  refine ⟨fun h _ he => h.injective he,?_⟩
  intro all i j ne
  by_contra! small
  let m := (1/2:ℝ) • (p i-p j)
  have hm : ‖m‖ ≤ r := by
    unfold m
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    linarith only [small]
  let e : I → V := fun k => if k = i then -m else if k = j then m else 0
  have he (k : I) : ‖e k‖ ≤ r := by
    unfold e
    split_ifs
    · rwa [norm_neg]
    · exact hm
    · simpa using hr
  apply ne
  apply all e he
  simp [e,ne.symm]
  unfold m
  module

theorem BendCertificates.obtuse (h : BendCertificates G p r) (he : ∀ i, ‖e i‖ ≤ r) :
    G.Obtuse (p+e) := by
  intro i j k a b ne
  have m := (h i j k a b ne).stable _ _ _ (he i) (he j) (he k)
  simp only [Pi.add_apply]
  rw [show p j+e j-(p i+e i) = p j-p i+e j-e i by abel,
      show p k+e k-(p i+e i) = p k-p i+e k-e i by abel]
  exact m

theorem BendCertificates.robust (h : BendCertificates G p r) (c : SiteClearance p r) :
    Robust G p r :=
  fun _ he => ⟨c.injective he,h.obtuse he⟩

theorem BendGaps.certificates (g : BendGaps G p r) (hr : 0 ≤ r) : BendCertificates G p r := by
  intro i j k a b ne
  apply cert_of_gap hr
  rw [sub_sub_sub_cancel_right]
  exact g i j k a b ne

theorem Robust.local_stable (h : Robust G p r) (hr : 0 ≤ r)
    {i j k : I} (a : G.edge i j) (b : G.edge i k) (ne : j ≠ k) :
    Stable (p j-p i) (p k-p i) r := by
  classical
  intro x y z hx hy hz
  have ji : j ≠ i := fun n => G.loopless i (n ▸ a)
  have ki : k ≠ i := fun n => G.loopless i (n ▸ b)
  let e : I → V := fun l => if l = i then x else if l = j then y else if l = k then z else 0
  have he (l : I) : ‖e l‖ ≤ r := by
    unfold e
    split_ifs
    · exact hx
    · exact hy
    · exact hz
    · simpa using hr
  have d := (h e he).2 i j k a b ne
  simp [e,ji,ki,ne.symm] at d
  rw [show p j-p i+y-x = p j+y-(p i+x) by abel,
      show p k-p i+z-x = p k+z-(p i+x) by abel]
  exact d

theorem robust_iff (hr : 0 ≤ r) (arm : EqualArms G p) :
    Robust G p r ↔ SiteClearance p r ∧ BendGaps G p r := by
  refine ⟨fun h => ⟨(clearance_iff hr).mpr fun e he => (h e he).1,?_⟩,
    fun h => (h.2.certificates hr).robust h.1⟩
  intro i j k a b ne
  have g := (stable_iff_gap hr (arm i j k a b ne)).mp (h.local_stable hr a b ne)
  rwa [sub_sub_sub_cancel_right] at g

variable [DecidableRel G.edge]

theorem BendCertificates.every_height (h : BendCertificates G p r) (he : ∀ i, ‖e i‖ ≤ r) :
    G.EveryHeight (p+e) := by
  have n : G.Nonacute (p+e) := fun i j k a b ne => (h.obtuse he i j k a b ne).le
  exact fun _ _ _ _ lt => G.independent_of_height n lt

theorem BendCertificates.orders [Fintype I] (h : BendCertificates G p r)
    (c : SiteClearance p r) (he : ∀ i, ‖e i‖ ≤ r) :
    Function.Injective (p+e) ∧ G.Obtuse (p+e) ∧ G.EveryHeight (p+e) ∧
      ∃ (d : V) (xs : List I), xs.Nodup ∧ (∀ i, i ∈ xs) ∧
        xs.Pairwise (fun i j => ⟪d,(p+e) j⟫_ℝ < ⟪d,(p+e) i⟫_ℝ) :=
  ⟨c.injective he,h.obtuse he,h.every_height he,height_order (c.injective he)⟩

assert_kernel_only SiteClearance.injective
assert_kernel_only clearance_iff
assert_kernel_only BendCertificates.obtuse
assert_kernel_only BendCertificates.robust
assert_kernel_only BendGaps.certificates
assert_kernel_only Robust.local_stable
assert_kernel_only robust_iff
assert_kernel_only BendCertificates.every_height
assert_kernel_only BendCertificates.orders
end
end TetraStereo.Combinatorics.Universal.Binary
