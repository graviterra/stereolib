import TetraStereo.Combinatorics.UniversalContactCertificate
import TetraStereo.Combinatorics.UniversalContactSimplePose

/-!
# Decoding exact representatives of every path component

A certificate stores rational S and the final table. Fix any input
bit per representative. A coordinate query scans the table for one
tip and returns three rational coefficient/radicand pairs. The real
interpretation is part of the correctness theorem, not the cost.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data
open HexagonCage.Runtime Parity HexagonStrip Set

variable {J E : Type} [DecidableEq J] (D : Data J E) (s : ℚ) (t : Rows J) (g : J → Bool)

def queryM : Fin 3 ⊕ J → Meter RadicalTriple
  | .inl x => siteM s D.k (fun _ => false) (.inl x)
  | .inr x =>
    ((readM x t).localOp (value g)).next fun bit =>
      siteM s D.k (fun _ => bit) (.inr x)

theorem queryM_out (x : Fin 3 ⊕ J) :
    (D.queryM s t g x).out = (siteM s D.k (paint t g) x).out := by
  cases x <;> rfl

theorem queryM_steps (x : Fin 3 ⊕ J) :
    (D.queryM s t g x).steps = Sum.elim (fun _ => 4) (fun _ => 3*t.length+16) x := by
  cases x with
  | inl i => rfl
  | inr i =>
    simp only [queryM,Meter.next,Meter.localOp,siteM_steps_tip,readM_steps,Sum.elim_inr]

noncomputable def witness (x : Fin 3 ⊕ J) := (D.queryM s t g x).out.eval

variable {D s t}

theorem witness_sound (h : D.Listed) (result : D.certificateM.out = some (s,t)) :
    D.witness s t g ∈ D.region ∧ AtBase D.K s (D.witness s t g) ∧
      Marks (paint t g) (D.witness s t g) := by
  obtain ⟨⟨v,ok⟩,rfl,rfl⟩ := (certificateM_iff h).mp result
  have lower := ((joint h v).mp ok).1
  have a : (D.l : ℝ) ≤ D.S := Rat.cast_le.mpr lower
  have pos := v.pos.trans_le a
  have cap := D.S_top
  have less := cap.trans_lt (v.top_lt h)
  let b := paint D.table g
  have w : D.witness D.S D.table g = radicalPose D.S D.k b := by
    funext x
    rw [witness,queryM_out]
    rfl
  rw [w]
  obtain ⟨f,m⟩ := radical_spec D.S D.k b pos less v.hK (fun i => cap.trans (v.top_le h i))
  have acc := (table_iff h v ok b).mp ⟨g,rfl⟩
  exact ⟨⟨⟨_,⟨a,D.S_cap.trans (min_le_left _ _)⟩,f⟩,
    (m.bands f pos cap (v.top_lt h)).mp acc⟩,f,m⟩

theorem witness_complete (h : D.Listed) (result : D.certificateM.out = some (s,t))
    {p : (Fin 3 ⊕ J) → V} (hp : p ∈ D.region) :
    ∃ g, JoinedIn D.region p (D.witness s t g) := by
  letI := h.finite
  letI := h.inhabited
  obtain ⟨⟨v,_⟩,rfl,rfl⟩ := (certificateM_iff h).mp result
  obtain ⟨g,eq⟩ := table_complete h v hp
  obtain ⟨hq,_,mark⟩ := witness_sound g h result
  rw [eq] at mark
  exact ⟨g,((signs_marked p).compatible mark).join v.pos v.hK
    (contacts_screen _ _ _ _ _) hp hq⟩

assert_kernel_only queryM_out
assert_kernel_only queryM_steps
assert_kernel_only witness_sound
assert_kernel_only witness_complete
end TetraStereo.Combinatorics.Universal.Flip.Fan.Data
