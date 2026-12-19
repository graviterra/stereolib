import TetraStereo.Combinatorics.UniversalRingNetworkSensorAnalytic

/-!
# Symmetry breaking in a fixed-length ring system

The only analytic input is a family of Cartesian coordinates. Locks,
injectivity and any additional admissibility tests can be imposed on the
branch. A locally constant observation need not be analytic.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorAnalytic
open HexagonStrip Filter Topology Set Equiv Flex
noncomputable section

variable {I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {q : X → I → V}

theorem cartesian (op : IsOpen U) (conn : IsPreconnected U)
    (coords : ∀ i k, AnalyticOnNhd ℝ (fun x => q x i k) U) :
    Chart U (fun x => table (q x)) := by
  refine ⟨op,conn,?_⟩
  rintro ⟨i,j⟩
  have sum (x : X) : table (q x) (i,j) =
      (q x i 0 - q x j 0)^2 + (q x i 1 - q x j 1)^2 + (q x i 2 - q x j 2)^2 := by
    simp [table,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,add_assoc]
  simp only [sum]
  have a (k : Fin 3) := ((coords i k).sub (coords j k)).pow 2
  exact ((a 0).add (a 1)).add (a 2)

/-- Different allowed configurations along the branch may certify loss
of different permutations. A single nearby configuration then loses them
all while retaining the entire reading. Additional local exclusions can
be included in the reading or in the domain. -/
theorem fixed_lengths_iff {bond : I → I → Prop} {p : I → V}
    (op : IsOpen U) (conn : IsPreconnected U)
    (coords : ∀ i k, AnalyticOnNhd ℝ (fun x => q x i k) U)
    (locked : ∀ x ∈ U, Locked bond p (q x))
    (inj : ∀ x ∈ U, Function.Injective (q x))
    {K : Set (Perm I)} (fin : K.Finite) {x : X} (u : x ∈ U)
    {Y : Type} (read : Table I → Y)
    (stable : ∀ᶠ y in 𝓝 x, read (table (q y)) = read (table (q x))) :
    (∃ᶠ y in 𝓝 x, y ∈ U ∧ Locked bond p (q y) ∧ Function.Injective (q y) ∧
      read (table (q y)) = read (table (q x)) ∧
      ∀ g ∈ K, g ≠ 1 → ¬ Preserved (table (q y)) g) ↔
    ∀ g ∈ K, g ≠ 1 → ∃ y ∈ U, ¬ Preserved (table (q y)) g := by
  constructor
  · intro m g h t
    obtain ⟨y,v,_,_,_,b⟩ := m.exists
    exact ⟨y,v,b g h t⟩
  intro b
  have split : ∀ g ∈ K \ {1}, ∃ y ∈ U, g ∉ mask (table (q y)) :=
    fun g h => b g h.1 h.2
  apply (((cartesian op conn coords).recur_iff fin.diff u read stable).mpr split).mono
  rintro y ⟨⟨v,s⟩,m⟩
  exact ⟨v,locked y v,inj y v,m,fun g h t => s g ⟨h,t⟩⟩

assert_kernel_only cartesian
assert_kernel_only fixed_lengths_iff

end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorAnalytic

