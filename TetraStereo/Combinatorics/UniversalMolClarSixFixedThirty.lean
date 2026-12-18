import TetraStereo.Combinatorics.UniversalMolClarSixLocal

/-! # Thirty moments determine the low fixed-pair setting -/
namespace TetraStereo.Clar.Patch50.FixedPair
open Six Quantum Cell
open scoped Classical
noncomputable section

def first30 (i : Fin 30) := extraWord ⟨i.val,by omega⟩

theorem first_weight (i : Fin 30) : weight (first30 i) = 4 := by
  rw [first30,extra_weight,if_pos i.isLt]

theorem first_pair (i : Fin 30) : ∃ x y, Valid x y ∧ first30 i = pairWord x y := by
  obtain ⟨nd,a,b,len⟩ := spectator_spec ⟨i.val,by omega⟩
  rw [if_pos i.isLt] at len
  obtain ⟨x,y,e⟩ := List.length_eq_two.mp len
  rw [e] at nd a b
  exact ⟨x,y,⟨nd,a,b⟩,by rw [first30,extraWord,e];rfl⟩

variable {r s : ℕ} {A : Ens Space r} {B : Ens Space s}

theorem Calibrated.hits (h : Calibrated A B) : Hits first30 A B := by
  intro i
  obtain ⟨x,y,v,e⟩ := first_pair i
  rw [e]
  exact h x y v

theorem last_resolves : Resolves (Known center) (fun i => probe (matrix (lastNine i))) := by
  rintro A ⟨_,a,_,z⟩ g hit
  exact adequate (drawn _) a z g.2.calibrated (fun i => probe_eq (hit i))

theorem complete_head (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B)
    (z : SameZ A B) (hit : Hits first30 A B) : Calibrated A B := by
  obtain ⟨x,tail⟩ := interpolate hidden_inj keep (by simp [Wide,Branch]) lastNine last_resolves A B
  obtain ⟨C,D,c,d,u,eq⟩ := correction ha hb z (combine hidden x)
  have high : Products C D := by
    apply (extra_iff c d).mpr
    refine ⟨u,fun i => ?_⟩
    by_cases p : i.val < 30
    · let j : Fin 30 := ⟨i.val,p⟩
      change read C (matrix (first30 j)) = read D (matrix (first30 j))
      obtain ⟨a,b,v,e⟩ := first_pair j
      apply (eq _).mpr
      rw [hit j,sub_self,e,combine_zero (hidden_zero v) x]
    let k : Fin 9 := ⟨i.val - 30,by omega⟩
    have e : i = ⟨30+k.val,by omega⟩ := Fin.ext (by simp only [k];omega)
    rw [e]
    exact (eq _).mpr (tail k)
  intro a b v
  have real : RealWord (pairWord a b) := labels_real _ _
  exact sub_eq_zero.mp (((eq _).mp (products_iff.mp high _ real)).trans
    (combine_zero (hidden_zero v) x))

theorem local_iff (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B)
    (z : SameZ A B) : Local A B ↔ Hits first30 A B :=
  ⟨fun h => h.calibrated.hits,fun h => (complete_head ha hb z h).local
    (invariant_of_drawn ha) (invariant_of_drawn hb) z⟩

assert_kernel_only first_pair
assert_kernel_only local_iff
end
end TetraStereo.Clar.Patch50.FixedPair
