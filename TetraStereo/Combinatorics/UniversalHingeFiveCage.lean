import TetraStereo.Combinatorics.UniversalHingeFiveEdges
import TetraStereo.Combinatorics.UniversalHingePair

/-!
# Sharp bridge cosine threshold in three dimensions

Five junctions are joined by all ten private bridges. Each bridge is
an atom with two unit bonds, with a cosine tolerance around −1/3.
The actual bonds, not the virtual junction spans, must be disjoint
when nonincident. The threshold is attained with all 15 sites distinct.
No angle window at the degree-four junctions or nonbonded clearance is
imposed here.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Five
open HexagonStrip
noncomputable section

def Realizable (δ : ℝ) :=
  ∃ (x : Fin 5 → V) (xs : List V), Fits δ x xs ∧
    Net.Drawing (xs ++ List.ofFn x) (bridgeEdges (pairs x) xs)

theorem Fits.counts {δ : ℝ} {x : Fin 5 → V} {xs : List V} (h : Fits δ x xs) :
    (xs ++ List.ofFn x).length = 15 ∧ (bridgeEdges (pairs x) xs).length = 20 := by
  constructor
  · simp [h.length]
  have n : (pairs x).length = 10 := by rw [pairs,List.length_map]; rfl
  simp [bridgeEdges,List.length_flatMap,List.map_const',h.length,n]

theorem attained :
    ∃ xs : List V, Fits (20/57) junctions xs ∧
      SkewScene ⟨xs ++ List.ofFn junctions,bridgeEdges (pairs junctions) xs⟩ := by
  have bent : ∀ {u v w : V}, u ∈ List.ofFn junctions → v ∈ List.ofFn junctions →
      w ∈ List.ofFn junctions → u ≠ v → u ≠ w → v ≠ w → Bent u v w := by
    intro u v w hu hv hw uv uw vw
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hu
    obtain ⟨j,rfl⟩ := (List.mem_ofFn' _ _).mp hv
    obtain ⟨k,rfl⟩ := (List.mem_ofFn' _ _).mp hw
    exact junctions_bent i j k (ne_of_apply_ne junctions uv) (ne_of_apply_ne junctions uw)
      (ne_of_apply_ne junctions vw)
  have ok : ∀ e ∈ pairs junctions, e.1 ∈ List.ofFn junctions ∧ e.2 ∈ List.ofFn junctions ∧
      0 < ‖e.1-e.2‖ ∧ ‖e.1-e.2‖ < 2 := by
    intro e mem
    obtain ⟨i,j,h,rfl⟩ := pairs_ex mem
    obtain ⟨a,b⟩ := junctions_dist i j h.ne
    exact ⟨(List.mem_ofFn' _ _).mpr ⟨i,rfl⟩,(List.mem_ofFn' _ _).mpr ⟨j,rfl⟩,zero_lt_one.trans a,b⟩
  obtain ⟨xs,unit,scene⟩ := unit_bridges_skew (List.ofFn junctions) (pairs junctions)
    (List.nodup_ofFn.mpr junctions_inj) bent ok
  exact ⟨xs,fits_iff.mpr ⟨junctions_limits le_rfl,unit⟩,scene⟩

theorem realizable_iff (δ : ℝ) : Realizable δ ↔ 20/57 ≤ δ := by
  constructor
  · rintro ⟨_,_,fit,_⟩
    exact fit.lower
  intro h
  obtain ⟨xs,fit,scene⟩ := attained
  exact ⟨junctions,xs,fits_iff.mpr ⟨junctions_limits h,(fits_iff.mp fit).2⟩,scene.drawing⟩

assert_kernel_only Fits.counts
assert_kernel_only attained
assert_kernel_only realizable_iff
end
end TetraStereo.Combinatorics.Universal.Hinge.Five
