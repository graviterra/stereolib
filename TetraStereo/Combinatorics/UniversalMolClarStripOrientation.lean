import TetraStereo.Combinatorics.UniversalMolClarStripActive

/-! # Recovering the original orientation of a two-choice cycle

If the only possible perimeter partners are those of a given pair
of matchings, the two perimeter matchings agree with that pair
in a single order around the whole cycle. Consequently the signed
incidence vector is the drop of the region indicator, up to sign.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {P Q Z W : Perm I}
  {a : Chart E} {B : Finset Point} {S : Finset (Face B)}

theorem Single.reverse (one : Single P Q) : Single Q P := by
  obtain ⟨r,m⟩ := one.active
  refine ⟨⟨r,Ne.symm m⟩,?_⟩
  intro p h s t hs ht
  apply one.sync p _ s t (Ne.symm hs) (Ne.symm ht)
  intro x hx
  have eq : step Q P (step P Q x) = x := by simp [step]
  have k := h (step P Q x) (Ne.symm ((step_moves P Q x).mpr hx))
  rw [eq] at k
  exact k.symm

theorem Region.orient (H : Region a Z W S)
    (hp : Allowed E P) (hq : Allowed E Q) (one : Single P Q)
    (same : ∀ r, Moves Z W r ↔ Moves P Q r)
    (allowed : ∀ r, Moves Z W r → (Z r = P r ∨ Z r = Q r) ∧ (W r = P r ∨ W r = Q r)) :
    Region a P Q S ∨ Region a Q P S := by
  have pair (r) (h : Moves P Q r) :
      (Z r = P r ∧ W r = Q r) ∨ (Z r = Q r ∧ W r = P r) := by
    have ne := (same r).mpr h
    obtain ⟨u,v⟩ := allowed r ne
    unfold Moves at ne
    grind
  have sync (r) (m : Moves P Q r) : Z (step P Q r) = P (step P Q r) ↔ Z r = P r := by
    have ne : step P Q r ≠ r := mt (step_fixed ..).mp m
    have n := (step_moves P Q r).mpr m
    constructor
    · intro t
      rcases pair _ m with l|l
      · exact l.1
      exact (ne (Z.injective (t.trans ((follow ..).trans l.1.symm)))).elim
    intro t
    rcases pair _ n with k|k
    · exact k.1
    have w : W r = Q r := (pair _ m).resolve_right
      (fun b => m (b.1.symm.trans t)) |>.2
    exact (ne (W.injective (k.2.trans ((follow ..).trans w.symm)))).elim
  obtain ⟨s,ms⟩ := one.active
  have quiet (e : Edge E) (m : ¬Moves P Q (R e)) :
      drop (net a B) (mark S) e = 0 ∧ Q (R e) = P (R e) := by
    have f : W (R e) = Z (R e) := not_not.mp (mt (same _).mp m)
    exact ⟨by rw [H.inc];simp [price,f],not_not.mp m⟩
  by_cases k : Z s = P s
  · left
    refine ⟨hp,hq,one,H.out,?_⟩
    intro e
    by_cases m : Moves P Q (R e)
    · have z := (one.sync (fun r => Z r = P r) sync _ _ ms m).mp k
      have w := ((pair _ m).resolve_right (fun b => m (b.1.symm.trans z))).2
      rw [H.inc];simp [price,z,w]
    rw [(quiet _ m).1];simp [price,(quiet _ m).2]
  right
  refine ⟨hq,hp,one.reverse,H.out,?_⟩
  intro e
  by_cases m : Moves P Q (R e)
  · have z := mt (one.sync (fun r => Z r = P r) sync _ _ ms m).mpr k
    obtain ⟨t,w⟩ := (pair _ m).resolve_left (fun b => z b.1)
    rw [H.inc];simp [price,t,w]
  rw [(quiet _ m).1];simp [price,(quiet _ m).2]

theorem Region.wall_iff (H : Region a P Q S) (e : Edge E) :
    Wall (net a B) S e ↔ price P e ≠ price Q e := by
  rw [Wall,H.leaves,H.enters]
  unfold Moves price
  split_ifs <;> grind

assert_kernel_only Region.orient
assert_kernel_only Region.wall_iff
end
end TetraStereo.Clar.Hex.Strip
