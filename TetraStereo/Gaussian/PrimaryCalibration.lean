import TetraStereo.Gaussian.PrimaryLocalRank
import TetraStereo.Gaussian.PrimaryProgram

/-!
# Graviterra — deriving attainment certificates without a common lifting

For each fixed apparatus it suffices that the old rank identities hold
almost everywhere per label, and that each fixed split has its stated
mass and kernel intersections almost everywhere. The ultrafilter need
retain only the observed output rank and the countable kernel profile.
The resulting local representative is used only for this apparatus.
-/

noncomputable section
namespace Graviterra.Primary.Packing.Apparatus
open Chain Polynomial MeasureTheory Filter Topology
variable {K V ι P X : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup P] [Module K P] {T U : Module.End K V}
  {A B : Module.End K P} {f : ι → Sample K} {a : ℕ} [DecidableEq ι]
  {m : Multiset ι} [MeasurableSpace X] {μ : Measure X}
  {D : Apparatus f a m T U A B} {F : X → Law ι} {r : X → Submodule K V → ℝ}

theorem out_ok (D : Apparatus f a m T U A B)
    (pair : Pairwise fun i j => IsCoprime (f i).p (f j).p) : D.reference.ok (D.out A) := by
  rw [out,Wire.packed_eq _ D.e A T
    (stages_closed f m D.split (fun i => (D.split i).stableL) (fun i => (D.split i).stableR))
    (fun x => D.act x _ rfl),stages_eq]
  let g := fun i => (f i).p ^ (m.count i / (a*((f i).n+1))+1)
  exact (direct D.reference g (fun _ _ h => (pair h).pow)
    (fun i => (D.split i).output T) (fun i => (D.split i).out_ok)
    (fun i => (D.split i).inside) m.toFinset).1

structure Readings (D : Apparatus f a m T U A B) (μ : Measure X)
    (F : X → Law ι) (r : X → Submodule K V → ℝ) : Prop where
  rank : AERank D.reference μ r
  left : ∀ i, D.reference.ok (D.split i).left
  right : ∀ i, D.reference.ok (D.split i).right
  massL : ∀ i, ∀ᵐ x ∂μ, r x (D.split i).left = D.reference.r (D.split i).left
  massR : ∀ i, ∀ᵐ x ∂μ, r x (D.split i).right = D.reference.r (D.split i).right
  law : ∀ i j, ∀ᵐ x ∂μ, ((F x).primary i).w j = r x (level (aeval T (f i).p) j)
  splitL : ∀ i j, ∀ᵐ x ∂μ, r x ((D.split i).left ⊓ level (aeval T (f i).p) j) =
    r x (D.split i).left * r x (level (aeval T (f i).p) j)
  splitR : ∀ i j, ∀ᵐ x ∂μ, r x ((D.split i).right ⊓ level (aeval T (f i).p) j) =
    r x (D.split i).right * r x (level (aeval T (f i).p) j)

theorem Readings.certifies [Countable ι] (H : Readings D μ F r)
    (pair : Pairwise fun i j => IsCoprime (f i).p (f j).p) :
    ∀ᵐ x ∂μ, D.certifies pair (F x) (r x) := by
  let observe : X → Option (ι × ℕ) → ℝ := fun x i => match i with
    | none => r x (D.out A)
    | some (p,j) => ((F x).primary p).w j
  filter_upwards [select_ultra (μ := μ) observe] with x hx
  obtain ⟨S,le,t⟩ := hx
  obtain ⟨R,ok,lim⟩ := H.rank.lift le
  have read := tendsto_pi_nhds.mp t
  refine ⟨R,?_,Law.ext_w (fun i j => ?_),
    tendsto_nhds_unique (read none) (lim _ (D.out_ok pair))⟩
  · refine ⟨fun i => ⟨(D.split i).left,(D.split i).right,(D.split i).separate,
      (D.split i).stableL,(D.split i).stableR,?_,?_,?_,?_,?_,?_⟩,fun _ => ⟨rfl,rfl⟩⟩
    · exact (tendsto_nhds_unique_of_eventuallyEq (lim _ (H.left i)) tendsto_const_nhds
        ((H.massL i).filter_mono le)).trans (D.split i).massL
    · exact (tendsto_nhds_unique_of_eventuallyEq (lim _ (H.right i)) tendsto_const_nhds
        ((H.massR i).filter_mono le)).trans (D.split i).massR
    · rw [ok]; exact (D.split i).oldL
    · rw [ok]; exact (D.split i).oldR
    · exact fun j => tendsto_nhds_unique_of_eventuallyEq (lim _ ((D.split i).oldL j))
        ((lim _ (H.left i)).mul (lim _ (D.reference.ok_level _ j))) ((H.splitL i j).filter_mono le)
    exact fun j => tendsto_nhds_unique_of_eventuallyEq (lim _ ((D.split i).oldR j))
      ((lim _ (H.right i)).mul (lim _ (D.reference.ok_level _ j))) ((H.splitR i j).filter_mono le)
  exact tendsto_nhds_unique_of_eventuallyEq (read (some (i,j)))
    (lim _ (D.reference.ok_level (f i).p j)) ((H.law i j).filter_mono le)

end Graviterra.Primary.Packing.Apparatus

#print axioms Graviterra.Primary.Packing.Apparatus.out_ok
#print axioms Graviterra.Primary.Packing.Apparatus.Readings.certifies
