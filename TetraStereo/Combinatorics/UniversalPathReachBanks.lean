import TetraStereo.Combinatorics.UniversalPathReachCore

/-!
# One comparison for an entire two-neighbor junction

At a center b with two neighbors a and c, a single nonflat tip in
each neighboring closed star suffices. A single comparison supplies
their mutual distance. One use of the bridge rule per left site gives
its distance to the right tip. A second application reaches every
site across the junction. No bounded degree is assumed at a or c.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Reach

open HexagonStrip Atlas.Height
noncomputable section

variable {I : Type} {E : I → I → Prop} {p q w : I → V} {b : I}

theorem reads_between (hq : Reads3 E p q) (hw : Reads3 E p w) : Reads3 E q w :=
  fun x y h => Eq.trans (Eq.symm (hq x y h)) (hw x y h)

theorem solid_transfer {a c d : I} (solid : Solid p a b c d)
    (agree : ∀ i ∈ [a,b,c,d], ∀ j ∈ [a,b,c,d], Same p q i j) : Solid q a b c d := by
  let u : Four I := ⟨a,b,c,d⟩
  have raw : ∀ i ∈ u.sites, ∀ j ∈ u.sites, Exact p (table p) i j := fun _ _ _ _ => rfl
  have val := (mixed_exact u u raw).symm.trans (mixed_exact u u (p := q) (D := table p) agree)
  have nz : u.vol p * u.vol p ≠ 0 := mul_ne_zero solid solid
  rw [val] at nz
  exact left_ne_zero_of_mul nz

theorem star_transfer (sym : ∀ x y, E x y → E y x) (read : Reads3 E p q)
    (rank : StarRank E p b) : StarRank E q b := by
  obtain ⟨i,j,k,l,solid,inside⟩ := rank
  exact ⟨i,j,k,l,solid_transfer solid (fun x hx y hy =>
    star_pair sym read (.inl rfl) x (inside x hx) y (inside y hy)),inside⟩

structure Port (E : I → I → Prop) (p : I → V) (b : I) where
  a : I
  c : I
  x : I
  y : I
  first : E b a
  last : E b c
  only : ∀ z, E b z → z = a ∨ z = c
  left : Star E a x
  right : Star E c y
  high : Solid p a b c x
  far : Solid p a b c y

namespace Port

variable (t : Port E p b)

def bit (q : I → V) := side q t.a b t.c t.x t.y

theorem middle : ∀ z ∈ [t.a,b,t.c], Star E b z := by
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨.inr t.first,.inl rfl,.inr t.last⟩

theorem inside (sym : ∀ x y, E x y → E y x) (read : Reads3 E q w)
    (d z : I) (adj : E b d) (link : Star E d z) :
    ∀ i ∈ [t.a,b,t.c,z], ∀ j ∈ [t.a,b,t.c,z], Same q w i j := by
  have split (k) (h : k ∈ [t.a,b,t.c,z]) : Star E b k ∨ k = z := by
    rcases show k ∈ [t.a,b,t.c] ∨ k = z by simpa [or_assoc] using h with h' | h'
    · exact .inl (t.middle _ h')
    exact .inr h'
  intro i hi j hj
  rcases split i hi with l | rfl <;> rcases split j hj with r | rfl
  · exact star_pair sym read (.inl rfl) i l j r
  · exact star_pair sym read (.inr adj) i l _ link
  · exact star_pair sym read (.inr (sym _ _ adj)) _ link j r
  exact same_refl _ _ _

theorem solid (sym : ∀ x y, E x y → E y x) (read : Reads3 E p q)
    {d z : I} (adj : E b d) (link : Star E d z) (high : Solid p t.a b t.c z) :
    Solid q t.a b t.c z :=
  solid_transfer high (t.inside sym read d z adj link)

theorem across (sym : ∀ x y, E x y → E y x) (read : Reads3 E q w)
    (high : Solid q t.a b t.c t.x) (far : Solid q t.a b t.c t.y)
    (hit : Same q w t.x t.y) : Cross E q w t.a t.c := by
  have leg (d i z) (adj : E b d) (link : Star E d i) (known : Same q w i z) :
      ∀ j ∈ [t.a,b,t.c,z], Same q w i j := by
    intro j hj
    rcases show j ∈ [t.a,b,t.c] ∨ j = z by simpa [or_assoc] using hj with h | rfl
    · exact star_pair sym read (.inr (sym _ _ adj)) i link j (t.middle _ h)
    exact known
  intro i hi j hj
  have left : Same q w i t.y :=
    rule q w _ _ _ _ _ _ high (t.inside sym read _ _ t.first t.left)
      (leg _ _ _ t.first hi (star_pair sym read (.inl rfl) _ hi _ t.left))
      (leg _ _ _ t.last t.right (same_sym q w _ _ hit))
  exact rule q w _ _ _ _ _ _ far (t.inside sym read _ _ t.last t.right)
    (leg _ _ _ t.first hi left)
    (leg _ _ _ t.last hj (star_pair sym read (.inl rfl) _ hj _ t.right))

theorem cross_bit (sym : ∀ x y, E x y → E y x) (hq : Reads3 E p q) (hw : Reads3 E p w)
    (hit : t.bit q = t.bit w) : Cross E q w t.a t.c := by
  have high := t.solid sym hq t.first t.left t.high
  have far := t.solid sym hq t.last t.right t.far
  have read := reads_between hq hw
  apply t.across sym read high far
  apply rule3 q w t.x t.y t.a b t.c ⟨area_of_solid high,hit⟩
  · exact fun x hx y hy => star_pair sym read (.inl rfl) _ (t.middle _ hx) _ (t.middle _ hy)
  · exact fun z hz => star_pair sym read (.inr (sym _ _ t.first)) _ t.left z (t.middle z hz)
  exact fun z hz => star_pair sym read (.inr (sym _ _ t.last)) _ t.right z (t.middle z hz)

end Port

assert_kernel_only reads_between
assert_kernel_only solid_transfer
assert_kernel_only star_transfer
assert_kernel_only Port.solid
assert_kernel_only Port.across
assert_kernel_only Port.cross_bit
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Reach
