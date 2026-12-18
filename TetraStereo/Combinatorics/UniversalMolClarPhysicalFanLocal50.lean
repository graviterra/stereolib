import TetraStereo.Combinatorics.UniversalMolClarPhysicalFanRate50

/-! # Exact local audit size and the sites that cannot support recovery

At each center the largest star size also equals the minimum
number of comparisons certifying every failing incident pair.
At 34 centers even the entire family of incident pairs fails.
-/
namespace TetraStereo.Clar.Physical.Tile.Fan
open Finset Quantum Patch50
open scoped Classical
noncomputable section

variable {T : Type*} {r s : T → ℕ} {i : Site}
  {A : (t : T) → Ens (Bits Idx) (r t)} {B : (t : T) → Ens (Bits Idx) (s t)}

def Local (i : Site) (A : (t : T) → Ens (Bits Idx) (r t)) (B : (t : T) → Ens (Bits Idx) (s t)) :=
  ∀ j, i ≠ j → ¬SufficientPair G.edge i j →
    ∃ t, Distinct (A t) (B t) ∧ Probe.Joint (A t) (B t) i j

theorem local_pure (i : Site) :
    Local i (fun k => first (guard i k)) (fun k => second (guard i k)) := by
  intro j h n
  obtain ⟨k,d⟩ := obstruction h n
  exact ⟨k,different _,d⟩

theorem lower [Fintype T] (a : Local i A B) : rate i ≤ Fintype.card T := by
  choose f e using fun k => a _ (certified i k).1 (forbidden i k)
  have h : Function.Injective f := by
    intro k l v
    by_contra n
    obtain ⟨⟨x,m,y,p,_,d⟩,u⟩ := e k
    have w := (e l).2
    rw [←v] at w
    exact d (recovers_all x m y p n u w)
  simpa using Fintype.card_le_of_injective f h

theorem minimum (i : Site) :
    IsLeast {n : ℕ | ∃ (r s : Fin n → ℕ) (A : (t : Fin n) → Ens (Bits Idx) (r t))
      (B : (t : Fin n) → Ens (Bits Idx) (s t)), Local i A B} (rate i) := by
  refine ⟨⟨_,_,_,_,local_pure i⟩,?_⟩
  rintro n ⟨_,_,A,B,d⟩
  simpa using lower d

theorem inactive : ∀ i, rate i = 1 ↔ ∀ j, i ≠ j → ¬survivesAll i j := by
  unfold survivesAll survives
  decide +kernel

abbrev Others (i : Site) := {j : Site // i ≠ j}

theorem anchored (i : Site) :
    Probe.Family G.edge (fun _ : Others i => i) Subtype.val ↔ rate i ≠ 1 := by
  constructor
  · intro d n
    let k : Fin (rate i) := ⟨0,by omega⟩
    obtain ⟨a,m,b,t,e,x⟩ := different (guard i k)
    apply x
    apply d _ _ _ _ a m b t e
    rintro ⟨⟨j,h⟩,z⟩
    obtain ⟨l,q⟩ := obstruction h (mt (criterion h).mp ((inactive i).mp n j h))
    have v : l = k := Fin.ext (by omega)
    rw [v] at q
    exact q z
  intro n
  obtain ⟨j,g⟩ := not_forall.mp (mt (inactive i).mpr n)
  have h : i ≠ j := by_contra fun u => g (fun q => False.elim (u q))
  have p := (criterion h).mpr (by_contra fun u => g (fun _ => u))
  intro r s A B a ma b mb e d
  exact p _ _ _ _ a ma b mb e (fun z => d (⟨j,h⟩,z))

theorem conditional (i : Site) :
    Probe.Comprehensive G.edge (fun _ : Others i => i) Subtype.val ↔ rate i ≠ 1 :=
  (Probe.family_iff (fun j : Others i => j.property)).trans (anchored i)

theorem centers_count :
    (univ.filter fun i => rate i = 1).card = 34 ∧
    (univ.filter fun i => rate i = 4).card = 8 ∧
    (univ.filter fun i => rate i = 5).card = 6 ∧
    (univ.filter fun i => rate i = 6).card = 2 := by decide +kernel

assert_kernel_only local_pure
assert_kernel_only minimum
assert_kernel_only anchored
assert_kernel_only conditional
assert_kernel_only centers_count
end
end TetraStereo.Clar.Physical.Tile.Fan
