import TetraStereo.Combinatorics.UniversalMolClarParityWitness

/-! # A folded box cannot have just one regular crossing

The hypothesis near the crossing is an exact translation. A
separate local deformation will reduce a regular zero to this
case. No generic position of the grid relative to the crossing
or to the boundary values of the map is needed.
-/
namespace TetraStereo.Clar.Parity
open Finset Metric
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {a b y : Space ι} {h j : ι} {F : Space ι → Space ι}
  {R : Finset ι} {r : ℝ}

def Fold (a b : Space ι) (h : ι) (R : Finset ι) (F : Space ι → Space ι) :=
  ∀ z ∈ Set.Icc a b, z h = a h → F (reflect a b R z) = F z

omit [Fintype ι] in
theorem reflected (m : y ∈ Set.Icc a b) (R : Finset ι) :
    reflect a b R y ∈ Set.Icc a b := by
  constructor <;> intro i <;> simp only [reflect] <;>
    split <;> linarith [m.1 i,m.2 i]

theorem obstruction (inside : Between a b y) (c : Continuous F)
    (unique : ∀ z ∈ Set.Icc a b, F z = 0 → z = y)
    (t : h ∉ R) (rich : R.Nonempty) (fold : Fold a b h R F)
    (away : ∀ z ∈ Set.Icc a b, Ray j (F z) → Safe a b h z)
    (p : 0 < r) (straight : ∀ z, dist z y < r → F z = z - y) : False := by
  obtain ⟨n,δ,ε,M,q,near,sep⟩ := parameters inside c unique away p
  obtain ⟨base,v,cross⟩ := crossing inside M.positive
  let L := ((univ : Finset ι).erase j).toList
  have d : (j :: L).Nodup := List.nodup_cons.mpr ⟨by simp [L],nodup_toList _⟩
  have all (i) : i ∈ j :: L := by by_cases m : i = j <;> simp [m,L]
  let color := tint a b (2*n) F (j :: L)
  let z := sample a b (2*n)
  have pair : Folded color (2*n) h R := by
    intro x k m
    have low : z x h = a h := by simp [z,sample,m]
    have u := fold _ (sample_mem M.order M.positive k) low
    simp only [color,tint,reflect_sample a b R M.positive k,u]
  apply cubical d all t rich pair _ _ v
  · intro x k
    have dist := (k.tile M.order).close cross.tile M.radius M.narrow
    exact cross.tint k (straight _ (by linarith)) _
  · intro u m ne
    exact (M.cross all (grid m) q near straight ne).unique M.order cross
  · intro i ne u m e
    apply M.side all ((grid m).low i) sep
    intro x k s
    have b := s.2 i ne
    rw [sample,k.same,e,at_zero] at b
    exact (lt_irrefl _ b).elim
  intro i u m e
  apply M.side all ((grid m).high (mem_univ i)) sep
  intro x k s
  have b := s.1 i
  rw [sample,k.same,up_same,e,at_end _ _ M.positive] at b
  exact lt_irrefl _ b

assert_kernel_only obstruction
end
end TetraStereo.Clar.Parity
