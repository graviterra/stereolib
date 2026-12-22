import TetraStereo.Gaussian.ScalarFrameTests

/-!
# Graviterra — reducing the whole observed diagram to shared rational tests

Every observed predicate is a uniform test on transposed copies.
Consequently, for a map commuting with all broadcasts, being an old
graph is already decided by the countable shared prototypes.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Shear ScalarWitness ScalarTerms ScalarTable Cycle
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]
  {P : Set (J → V I u hu)} {X : V I u hu → V I u hu}

def shared (I : Type) [Fintype I] [Nonempty I] [Module ℚ (V I u hu)] :=
  (raw u hu I).completed

theorem below (hp : (shared u hu I).has P) : (observed I u hu).has P :=
  bare_observed u hu (selected_le u hu (sensorsB I) (sensorsP I) hp)

theorem finite (hp : (ScalarGenerated.fragment (sensors u hu (codes I))).has P) :
    (shared u hu I).has (amp P) := by
  have a : ∀ i, (pulled (shared u hu I)).has ((sensors u hu (codes I)).pred i) := by
    rintro (c|e)
    · exact tests u hu c
    exact selector u hu (shared u hu I) e
  exact ScalarSyntax.generated _ _ (ScalarGenerated.accepts _ a
    (linear _ (raw u hu I).linear)) hp

theorem reduce (hp : (observed I u hu).has P) : (shared u hu I).has (amp P) := by
  apply (raw u hu I).closed (arithmetic hp.1)
  intro ε hε
  have a : 0 < (Fintype.card I : ℝ) := by positivity
  obtain ⟨Q,hq,d⟩ := hp.2 _ (div_pos hε a)
  refine ⟨amp Q,finite u hu hq,?_⟩
  rw [dist_scale hp.1 (ScalarGenerated.inside (data u hu (codes I)) hq),mul_comm]
  exact (lt_div_iff₀ a).mp d

theorem graph_iff (hx : Uniform X) :
    (observed I u hu).has (ScalarTerms.graph X) ↔ (shared u hu I).has (ScalarTerms.graph X) := by
  refine ⟨fun hp => ?_,below u hu⟩
  have a := reduce u hu hp
  rw [amp_graph hx] at a
  have b := (shared u hu I).pull Prod.fst a
  convert b using 1
  ext v
  exact ⟨fun h _ => h,fun h => h (Classical.arbitrary I)⟩

theorem uniform_of_preserves (keep : Preserves (observed I u hu) X) : Uniform X := by
  intro i x
  exact keep (has_frame u hu (codes I) (fun _ => some i))
    (ScalarLift.pair x (broadcast u hu i x)) rfl

theorem from_shared (hx : Uniform X) (keep : Preserves (shared u hu I) X) :
    Preserves (observed I u hu) X := by
  intro K _ Q hq v hv
  let z : K × I → V I u hu := swap K (v ∘ Prod.fst)
  have e (i : I) : row i z = v := by
    unfold row z
    rw [swap_twice]
    rfl
  have f : z ∈ amp Q := fun i => by rw [e]; exact hv
  have g := keep (reduce u hu hq) z f (Classical.arbitrary I)
  rw [row_map hx,e] at g
  exact g

theorem preserves_iff :
    Preserves (observed I u hu) X ↔ Uniform X ∧ Preserves (shared u hu I) X :=
  ⟨fun k => ⟨uniform_of_preserves u hu k,fun {_} [_] {_} h => k (below u hu h)⟩,
    fun h => from_shared u hu h.1 h.2⟩

theorem ordinary_uniform (c : Dyadic.Field2) : Uniform (action I u hu c) :=
  uniform_of_preserves u hu ((experiment I u hu).keepC c)

theorem coefficients (I : Type) [Fintype I] [Nonempty I] [Module ℚ (V I u hu)] :
    visible I u hu = fieldOf u hu (sensorsB I) (sensorsP I) := by
  ext c
  exact (visible_iff I u hu c).trans ((graph_iff u hu (ordinary_uniform u hu c)).trans
    (fieldOf_iff u hu (sensorsB I) (sensorsP I) c).symm)

#print axioms reduce
#print axioms graph_iff
#print axioms from_shared
#print axioms preserves_iff
#print axioms coefficients

end Graviterra.Gaussian.Fold
end
