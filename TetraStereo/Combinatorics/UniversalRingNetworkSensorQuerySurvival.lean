import TetraStereo.Combinatorics.UniversalRingNetworkSensorQueryRobust

/-!
# A survival test with no symmetry group supplied

From a bond graph, its reference table, a polynomial guard and a bank
of thresholds, compute the relevant permutations. Require a feasible,
geometrically symmetric centre. In every neighbourhood ask for an
injective realization breaking all nonidentity geometric symmetries of
the graph while retaining its entire original observation group under
every independent readout error in the specified box.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorQuery
open Equiv Set HexagonStrip Universal UniversalStereo Universal.Choice.Orbit
open Universal.Energy.Scale Recover

variable {I : Type}
open SensorOrbit

def candidate (bond : I → I → Prop) (g : Perm I) :=
  g ≠ 1 ∧ ∀ i j, bond (g i) (g j) ↔ bond i j

def seen (bank : List ℚ) (D : Table I) (g : Perm I) :=
  ∀ t ∈ bank, g ∈ mask (cut D (t : ℝ))

def survivors (bond : I → I → Prop) (D : Table I)
    (extra : Formula (I × I)) (bank : List ℚ) (r : ℚ) : Set (Table I) :=
  {E | E ∈ feasible bond D extra ∧
    (∀ g, candidate bond g → ¬ Preserved E g) ∧
    ∀ F, Within E F (r : ℝ) → ∀ g, candidate bond g → seen bank D g → seen bank F g}

variable (atoms : List I) (bond : I → I → Prop) (extra : Formula (I × I))
  (bank : List ℚ) (r : ℚ) [DecidableEq I] [DecidableRel bond]

def moves := (allPerms atoms).filter fun g =>
  (atoms.any fun i => decide (g i ≠ i)) &&
  (atoms.all fun i => atoms.all fun j => decide (bond (g i) (g j) ↔ bond i j))

theorem mem_moves (full : ∀ i, i ∈ atoms) (g : Perm I) :
    g ∈ moves atoms bond ↔ candidate bond g := by
  have member := mem_allPerms atoms g (fun i e => (e (full i)).elim)
  rw [moves,List.mem_filter,and_iff_right member]
  simp only [Bool.and_eq_true,List.any_eq_true,List.all_eq_true,decide_eq_true_eq,
    full,true_and,true_implies,candidate]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨i,h⟩ e
    exact h (Equiv.congr_fun e i)
  intro n
  by_contra! h
  exact n (Equiv.ext h)

def retained (D : I × I → ℚ) :=
  (moves atoms bond).filter fun g => bank.all fun t =>
    (sensorF atoms (contact t) g).check D

theorem mem_retained (full : ∀ i, i ∈ atoms) (D : I × I → ℚ) (g : Perm I) :
    g ∈ retained atoms bond bank D ↔ candidate bond g ∧ seen bank (fun ij => (D ij : ℝ)) g := by
  simp only [retained,List.mem_filter,mem_moves atoms bond full,List.all_eq_true,
    Formula.check_iff,sensorF_iff atoms _ full,keeps_contact,seen,cut_iff]
  apply and_congr_right
  intro _
  exact ⟨fun h t e x => (h t e x.1 x.2).symm,fun h t e i j => (h t e (i,j)).symm⟩

theorem survivor_eq (full : ∀ i, i ∈ atoms) (D : I × I → ℚ) :
    robustWindow bond (fun ij => (D ij : ℝ)) extra (moves atoms bond)
        (retained atoms bond bank D) bank r =
      survivors bond (fun ij => (D ij : ℝ)) extra bank r := by
  ext E
  simp only [robustWindow,survivors,feasible,mem_setOf_eq,mem_moves atoms bond full,
    safe,mem_retained atoms bond bank full,seen]
  constructor
  · rintro ⟨a,b,c,h,u⟩
    exact ⟨⟨a,b,c⟩,h,fun F e g p v t w => u F e t w g ⟨p,v⟩⟩
  rintro ⟨⟨a,b,c⟩,h,u⟩
  exact ⟨a,b,c,h,fun F e t w g p => u F e g p.1 p.2 t w⟩

private def original (D : I × I → ℚ) :=
  if h : atoms = [] then false else
    ((Decision.feasibleF atoms [] (atoms.head h)).check D && extra.check D) &&
      (moves atoms bond).any (fun g => (geometricF atoms g).check D)

private theorem original_iff (full : ∀ i, i ∈ atoms) (D : I × I → ℚ) :
    original atoms bond extra D = true ↔
      let E : Table I := fun ij => (D ij : ℝ)
      E ∈ feasible bond E extra ∧ ∃ g, candidate bond g ∧ Preserved E g := by
  unfold original
  split
  · rename_i h
    refine ⟨by simp,?_⟩
    rintro ⟨_,g,⟨n,_⟩,_⟩
    exact (n (Equiv.ext fun i => (List.not_mem_nil (h ▸ full i)).elim)).elim
  simp only [Bool.and_eq_true,List.any_eq_true,mem_moves atoms bond full,Formula.check_iff,
    geometricF_iff atoms full, Decision.feasibleF_iff atoms [] full]
  simp [feasible,Decision.family,Realizes]

def survivalCheck (D : I × I → ℚ) : Bool :=
  original atoms bond extra D &&
    robustGerm atoms bond extra (moves atoms bond) (retained atoms bond bank D) bank r D

theorem survivalCheck_iff [Fintype I] (full : ∀ i, i ∈ atoms) (hr : 0 ≤ r)
    (D : I × I → ℚ) :
    survivalCheck atoms bond extra bank r D = true ↔
      let E : Table I := fun ij => (D ij : ℝ)
      (E ∈ feasible bond E extra ∧ ∃ g, candidate bond g ∧ Preserved E g) ∧
      E ∈ closure (survivors bond E extra bank r) := by
  rw [survivalCheck,Bool.and_eq_true,original_iff atoms bond extra full,
    robustGerm_iff atoms bond _ _ _ _ r full hr,survivor_eq atoms bond extra bank r full]

assert_kernel_only mem_moves
assert_kernel_only mem_retained
assert_kernel_only survivor_eq
assert_kernel_only survivalCheck_iff
end TetraStereo.Combinatorics.RingBoundary.Network.SensorQuery
