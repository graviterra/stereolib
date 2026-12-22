import TetraStereo.Replication.DelayPrices

/-!
# Low-cost static activations on a triangle with three attached triangles

The central edges point from a to b to c and from a to c.
The three other vertices come after both their neighbors (0),
between them (1) or before both (2). All but one pattern admit prices
certifying 44. In the last pattern we vary the costs to bound individual
row counts and one two-row sum.
-/
namespace Replication.GraphMargin.DelayCut

private def prices : Fin 3 → Fin 3 → Fin 3 → Prices :=
  ![![![(45,15,5,1,1,1), (41,19,3,1,1,5), (29,9,3,1,1,23)],
      ![(41,11,3,1,5,1), (33,11,1,1,3,3), (21,5,1,1,3,11)],
      ![(29,11,3,1,43,1), (21,11,1,1,27,3), (15,5,1,1,21,11)]],
    ![![(61,11,5,13,1,1), (81,17,3,19,1,5), (33,5,3,7,1,17)],
      ![(57,9,3,11,5,1), (49,9,1,11,3,3), (25,3,1,5,3,9)],
      ![(47,9,3,11,61,1), (43,9,1,11,49,3), (19,3,1,5,25,9)]],
    ![![(35,11,5,81,1,1), (35,17,3,105,1,5), (19,5,3,41,1,17)],
      ![(35,9,3,73,5,1), (27,9,1,65,3,3), (15,3,1,29,3,9)],
      ![(23,9,3,61,37,1), (15,9,1,49,21,3), (9,3,1,23,15,9)]]]

set_option maxHeartbeats 2000000 in
private theorem verified : ∀ i j k : Fin 3, (i = 0 ∧ j = 1 ∧ k = 2) ∨
    Good i j k (1,1,1,1,1,1) (prices i j k) 44 := by decide +kernel

theorem low_counts
    {a b c u v w ab ba ac ca bc cb au ua bu ub av va cv vc bw wb cw wc : ℕ}
    (ha : 1 + ab + ac + au + av ≤ a)
    (hb : 1 + ba + bc + bu + bw ≤ b)
    (hc : 1 + ca + cb + cv + cw ≤ c)
    (hu : 1 + ua + ub ≤ u)
    (hv : 1 + va + vc ≤ v)
    (hw : 1 + wb + wc ≤ w)
    (p : Points a ab ba) (q : Points a ac ca) (r : Points b bc cb)
    {i j k : Fin 3} (x : Route i a b u au ua bu ub) (y : Route j a c v av va cv vc)
    (z : Route k b c w bw wb cw wc)
    (small : a+b+c+u+v+w ≤ 43) :
    1 ≤ a ∧ 4 ≤ b ∧ 11 ≤ u ∧ 2 ≤ w ∧ 24 ≤ c+v := by
  have go := price_bound ha hb hc hu hv hw p q r x y z
  rcases verified i j k with ⟨rfl,rfl,rfl⟩|large
  · have L := go (1,3,1,1,1,1) (25,7,1,1,3,13) 50 (by decide +kernel)
    have M := go (1,1,1,3,1,1) (33,9,1,3,3,15) 64 (by decide +kernel)
    have N := go (1,1,1,1,1,3) (21,5,1,1,3,15) 46 (by decide +kernel)
    have O := go (1,1,3,1,3,1) (45,9,3,1,9,23) 90 (by decide +kernel)
    clear hb hc hu hv hw
    dsimp only at L M N O
    omega
  · have g := go _ _ _ large
    dsimp only at g
    omega
#print axioms low_counts
end Replication.GraphMargin.DelayCut
