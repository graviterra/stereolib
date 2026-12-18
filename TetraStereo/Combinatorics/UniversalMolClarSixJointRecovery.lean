import TetraStereo.Combinatorics.UniversalMolClarSixJoint

/-! # Exact recovery from a single supplementary setting -/
namespace TetraStereo.Clar.Patch50.Joint
open Six Quantum Cell Quantum.Ranks MvPolynomial
open scoped Classical
noncomputable section

variable {r s t : ℕ} {A : Ens Space r} {B : Ens Space s}

theorem read_alias (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B)
    (z : SameZ A B) (i : Fin 39) :
    spectatorSign (reroute i) * (read A (matrix (shifted i)) - read B (matrix (shifted i))) =
    spectatorSign (spectators i) * (read A (matrix (extraWord i)) - read B (matrix (extraWord i))) := by
  have vanish (x : Bits Idx) : eval (pt x) (portrait A - portrait B) = 0 := by
    rw [map_sub,portrait_z,portrait_z,z,sub_self]
  have e := Alias.kernel_alias
    (subtract_generated (portrait_generated ha) (portrait_generated hb)) vanish (spectators i)
  obtain ⟨a,b,c⟩ := routed i
  obtain ⟨d,f,g,_⟩ := spectator_spec i
  have u := invariant_of_drawn ha
  have v := invariant_of_drawn hb
  change testRow bothX (reroute i) _ = _ at e
  rw [row_difference u v z cut_sites (by decide) a b c,
    row_difference u v z cut_sites (by decide) d f g] at e
  exact e

theorem agrees (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B)
    (z : SameZ A B) (i : Fin 39) :
    read A (matrix (panel i)) = read B (matrix (panel i)) ↔
      read A (matrix (Hybrid.panel i)) = read B (matrix (Hybrid.panel i)) := by
  rw [panel,Hybrid.panel]
  cases Hybrid.key i with
  | inl j =>
    have u : spectatorSign (reroute j) ≠ 0 := by
      rw [←sign_z (routed j).1];exact gaugeSign_ne _
    have v : spectatorSign (spectators j) ≠ 0 := by
      rw [←sign_z (spectator_spec j).1];exact gaugeSign_ne _
    have e := congrArg (fun x : ℂ => x = 0) (read_alias ha hb z j)
    simpa only [mul_eq_zero,u,v,false_or,sub_eq_zero] using Iff.of_eq e
  | inr j => rfl

theorem complete (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B) :
    Products A B ↔ SameZ A B ∧ Hits panel A B := by
  constructor
  · exact fun h => ⟨((extra_iff ha hb).mp h).1,fun i => products_iff.mp h _ (real i)⟩
  rintro ⟨z,h⟩
  exact Hybrid.sufficient ha hb z fun i => (agrees ha hb z i).mp (h i)

theorem parts (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B)
    (z : SameZ A B) (four : 4 ≤ t) (five : t ≤ 5) :
    UpTo t (realPart A) (realPart B) ↔ Hits head A B := by
  rw [Hybrid.parts_iff ha hb z four five]
  exact forall_congr' fun i => (agrees ha hb z ⟨i.val,by omega⟩).symm

theorem short (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B)
    (z : SameZ A B) : Short A B ↔ Hits head A B := by
  rw [Hybrid.short_iff ha hb z]
  exact forall_congr' fun i => (agrees ha hb z ⟨i.val,by omega⟩).symm

theorem after_four (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B)
    (z : SameZ A B) (h : UpTo 4 (realPart A) (realPart B)) (last_eq : Hits last A B) :
    Products A B := by
  apply Hybrid.after_real_four ha hb z h
  exact fun i => (agrees ha hb z ⟨33+i.val,by omega⟩).mp (last_eq i)

assert_kernel_only read_alias
assert_kernel_only complete
assert_kernel_only parts
assert_kernel_only short
assert_kernel_only after_four
end
end TetraStereo.Clar.Patch50.Joint
