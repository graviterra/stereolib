import TetraStereo.Combinatorics.HexagonRealizeEdges

/-!
# Three interior releases on the 21-site strip

Each line is a direction word with two extra terminal choices. Releasing
the second, third or fourth of the five hands admits a completion that
keeps every pair of distinct sites at least one bond length apart.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

private def shortCode (r i : ℕ) : ℕ :=
  (if r = 1 then [1,2,1,0,1,2,1,2] else
   if r = 2 then [0,1,0,1,0,1,0,1] else
                 [0,1,0,1,2,1,0,1]).getD i 0

private theorem shortCode_valid : ∀ k : Fin 3,
    let r := k.val + 1
    let w := shortCode r
    (∀ i : Fin 8, w i < 3) ∧
    (∀ i : Fin 7, w i + 1 = w (i.val+1) ∨ w (i.val+1) + 1 = w i) ∧
    (∀ i : Fin 5, i.val ≠ r →
      decide (w (i.val+1) < w (i.val+2)) = decide (1 ≤ i.val ∧ i.val ≤ 3)) := by
  decide +kernel

theorem inner_release_separated (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 3) :
    ∃ A X B, Ideal 6 A X B ∧ Separated 6 A X B ∧
      ∀ i : ℕ, i < 5 → i ≠ r → hand A X i = decide (1 ≤ i ∧ i ≤ 3) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  let w := shortCode (n + 1)
  obtain ⟨hb,ha,hc⟩ := shortCode_valid ⟨n, by omega⟩
  have small (i : ℕ) (hi : i ≤ 6+1) : w i < 3 :=
    hb ⟨i, by omega⟩
  have bound (i : ℕ) (hi : i ≤ 6+1) : w i < 4 := (small i hi).trans (by decide)
  have adj (i : ℕ) (hi : i ≤ 6) : w i + 1 = w (i+1) ∨ w (i+1) + 1 = w i :=
    ha ⟨i, by omega⟩
  obtain ⟨A,X,B,h,hs,hh⟩ := realize (L := 6) bound adj
    (fun _ j _ hj _ _ _ => (small j hj).ne)
  refine ⟨A,X,B,h,hs,?_⟩
  intro i hi hne
  exact (hh i (by omega)).trans (hc ⟨i,hi⟩ hne)

theorem inner_release (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 3) :
    ∃ A X B, Ideal 6 A X B ∧ Embedded 6 A X B ∧
      ∀ i : ℕ, i < 5 → i ≠ r → hand A X i = decide (1 ≤ i ∧ i ≤ 3) := by
  obtain ⟨A,X,B,h,hs,hh⟩ := inner_release_separated r hr
  exact ⟨A,X,B,h,h.embedding hs,hh⟩

assert_kernel_only inner_release_separated
assert_kernel_only inner_release

end TetraStereo.Combinatorics.HexagonStrip
