import TetraStereo.Replication.DelaySunGraph

/-!
# Four response lengths on the 3-sun

The first edge forces the two initial responses to sum to at least
four. Adding w at b costs two more positions, exhausting the available
slack at a and b. The two edges to u must then be paid entirely at u.
-/
namespace Replication.GraphMargin.DelaySun
open Finset

theorem exclude (a b u w : Fin 6) (ab : graph.q a b = 2) (au : graph.q a u = 2)
    (bu : graph.q b u = 2) (bw : graph.q b w = 2) (aw : a ≠ w)
    (F : Fin 6 → Finset (Fin 6) → ℕ) (pos : ∀ i S, 0 < F i S)
    (start : ∀ i, F i ∅ = 1) (mon : ∀ i, Monotone (F i))
    (law : ∀ i j, i ≠ j → ∀ S T : Finset (Fin 6), j ∉ S → i ∉ T →
      graph.q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S)
    (A B U W : ℕ) (ha : F a univ ≤ A) (hb : F b univ ≤ B) (hu : F u univ ≤ U)
    (hw : F w univ ≤ W) (pa : 1 ≤ A) (pb : 4 ≤ B) (pu : 11 ≤ U)
    (pw : 2 ≤ W) (tiny : A+B+U+W ≤ 19) : False := by
  have ne {i j : Fin 6} (e : graph.q i j = 2) : i ≠ j := by
    rintro rfl
    rw [graph.diag] at e
    omega
  have first := law a b (ne ab) ∅ ∅ (notMem_empty _) (notMem_empty _)
  simp only [ab,start,insert_empty_eq,Nat.div_one] at first
  have ap := pos a {b}
  have bp := pos b {a}
  have al := (mon a (subset_univ {b})).trans ha
  have wl := (mon w (subset_univ {b})).trans hw
  have next := law b w (ne bw) {a} ∅ (by simpa using aw.symm) (notMem_empty _)
  simp only [bw,start,insert_empty_eq,Nat.div_one] at next
  have small : F w {b} - 1 < F b {a} := by omega
  rw [Nat.div_eq_of_lt small,add_zero] at next
  have bl := (mon b (subset_univ (insert w {a}))).trans hb
  have fullA : F a (insert u {b}) - F a {b} = 0 := by
    have := (mon a (subset_univ (insert u {b}))).trans ha
    omega
  have left := law a u (ne au) {b} ∅ (by simpa using (ne bu).symm) (notMem_empty _)
  rw [au,fullA,Nat.zero_div,zero_add,start,insert_empty_eq] at left
  have l := (Nat.le_div_iff_mul_le ap).mp left
  have uw : u ≠ w := by
    rintro rfl
    have := (mon u (subset_univ {a})).trans hw
    omega
  have fullB : F b (insert u (insert w {a})) - F b (insert w {a}) = 0 := by
    have := (mon b (subset_univ (insert u (insert w {a})))).trans hb
    omega
  have right := law b u (ne bu) (insert w {a}) {a}
    (by simp [uw,(ne au).symm]) (by simpa using (ne ab).symm)
  rw [bu,fullB,Nat.zero_div,zero_add] at right
  have r := (Nat.le_div_iff_mul_le (pos b (insert w {a}))).mp right
  have := (mon u (subset_univ (insert b {a}))).trans hu
  omega

#print axioms exclude
end Replication.GraphMargin.DelaySun
