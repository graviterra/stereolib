import TetraStereo.Combinatorics.UniversalAtlasHeight

/-!
# Five-label determination from relative orientation

The distance between two sites is forced by the three rows restricted
to the triangle and those two sites, plus one comparison of their
oriented volumes. Zero heights and repeated labels are allowed.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas.Height
open HexagonStrip

variable {I : Type} {a b c i j : I} {p q : I → V}

theorem Rows.pair_side (h : Rows a b c p q) (pos : 0 < area p a b c)
    (ss : side p a b c i j = side q a b c i j) : table p i j = table q i j :=
  h.entry pos i j (HexagonOrbit.same_of_sign (by rw [mul_pow,mul_pow,h.squared,h.squared]) ss)

theorem Rows.pair (h : Rows a b c p q) (pos : 0 < area p a b c)
    (si : decide (0 < vol p a b c i) = decide (0 < vol q a b c i))
    (sj : decide (0 < vol p a b c j) = decide (0 < vol q a b c j)) :
    table p i j = table q i j :=
  h.entry pos i j (congrArg₂ (· * ·) (HexagonOrbit.same_of_sign (h.squared i) si)
    (HexagonOrbit.same_of_sign (h.squared j) sj))

private theorem localize
    (h : ∀ x ∈ [a,b,c], ∀ y ∈ [a,b,c,i,j], table p x y = table q x y) :
    ∃ P Q, Rows a b c P Q ∧ (∀ t ∈ [a,b,c,i,j], P t = p t) ∧
      (∀ t ∈ [a,b,c,i,j], Q t = q t) := by
  classical
  let f t := if t ∈ [a,b,c,i,j] then t else a
  have fixed (t) (ht : t ∈ [a,b,c,i,j]) : f t = t := if_pos ht
  refine ⟨p ∘ f,q ∘ f,?_,fun t ht => congrArg p (fixed t ht),fun t ht => congrArg q (fixed t ht)⟩
  intro t ht u
  have fu : f u ∈ [a,b,c,i,j] := by unfold f; split <;> simp_all
  have ft : f t = t := fixed t (by simp at ht ⊢; tauto)
  change table p (f t) (f u) = table q (f t) (f u)
  rw [ft]
  exact h t ht _ fu

theorem pair_side (h : ∀ x ∈ [a,b,c], ∀ y ∈ [a,b,c,i,j], table p x y = table q x y)
    (pos : 0 < area p a b c) (ss : side p a b c i j = side q a b c i j) :
    table p i j = table q i j := by
  obtain ⟨P,Q,rows,l,r⟩ := localize h
  have hp : 0 < area P a b c := by simpa [area,gram,l] using pos
  have hs : side P a b c i j = side Q a b c i j := by
    simpa [side,vol,volumeAt,l,r] using ss
  simpa [table,l,r] using rows.pair_side hp hs

theorem pair (h : ∀ x ∈ [a,b,c], ∀ y ∈ [a,b,c,i,j], table p x y = table q x y)
    (pos : 0 < area p a b c)
    (si : decide (0 < vol p a b c i) = decide (0 < vol q a b c i))
    (sj : decide (0 < vol p a b c j) = decide (0 < vol q a b c j)) :
    table p i j = table q i j := by
  obtain ⟨P,Q,rows,l,r⟩ := localize h
  have hp : 0 < area P a b c := by simpa [area,gram,l] using pos
  have hi : decide (0 < vol P a b c i) = decide (0 < vol Q a b c i) := by
    simpa [vol,volumeAt,l,r] using si
  have hj : decide (0 < vol P a b c j) = decide (0 < vol Q a b c j) := by
    simpa [vol,volumeAt,l,r] using sj
  simpa [table,l,r] using rows.pair hp hi hj

assert_kernel_only Rows.pair
assert_kernel_only Rows.pair_side
assert_kernel_only pair
assert_kernel_only pair_side

end TetraStereo.Combinatorics.UniversalStereo.Atlas.Height
