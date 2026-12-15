import TetraStereo.Combinatorics.UniversalPlaneMultiplicity
import TetraStereo.Combinatorics.UniversalPlaneOrbit

/-!
# Exactly two proper-motion classes per completed distance table

Any original literal has nonzero oriented volume over the anchors, so
one sign distinguishes a placement from its reflection. Negating the
whole placement preserves the actual core and leg distance requests.
This pairing holds at arbitrary exact leg lengths, even below the
threshold for the independent hub count.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies.Multiplicity
open NAE HexagonStrip HexagonCage
noncomputable section

variable {n m : ℕ} (C : Fin m → Clause n) (d : ℝ)

abbrev Tables := ↥(Set.range fun p : Realizations C d => Atlas.Height.table p.val)

def distances (p : Realizations C d) : Tables C d := ⟨_,p,rfl⟩

def reflect (p : Realizations C d) : Realizations C d := by
  refine ⟨-p.val,fun _ _ eq => p.property.1 (neg_injective eq),?_,?_,?_⟩
  · intro j hj i
    exact (Atlas.neg_distance p.val (.inl i) (.inl j)).trans (p.property.2.1 j hj i)
  · intro j k
    exact (Atlas.neg_distance p.val (.inl _) (.inl _)).trans (p.property.2.2.1 j k)
  intro j k
  change ‖(-p.val) (.inr j) - (-p.val) (.inl _)‖^2 ∈ _
  rw [Atlas.neg_distance]
  exact p.property.2.2.2 j k

theorem reflected_table (p : Realizations C d) :
    distances C d (reflect C d p) = distances C d p :=
  Subtype.ext (funext fun i => funext fun j => Atlas.neg_distance p.val i j)

def literalCore (p : Realizations C d) : (frame (n+3*m)).Realization :=
  ⟨p.val ∘ Sum.inl,p.property.2.1,p.property.1.comp Sum.inl_injective⟩

variable (hn : 0 < n)

/-- Height sign of the first positive literal in the oriented anchor frame. -/
def bit (p : Realizations C d) : Bool :=
  (frame (n+3*m)).signs (literalCore C d p).val (.inr (⟨0,by omega⟩,false))

theorem reflected_bit (p : Realizations C d) :
    bit C d hn (reflect C d p) ≠ bit C d hn p := by
  let i : Label (n+3*m) := .inr (⟨0,by omega⟩,false)
  have pos : 0 < (frame _).h i := by rw [h_eq]; exact one_pos
  exact (frame _).reverse_side (by rw [u_one]; exact one_pos)
    (by rw [w_one]; exact one_pos) pos (literalCore C d p)

theorem bit_invariant {p q : Realizations C d} (mo : Proper p.val q.val) :
    bit C d hn p = bit C d hn q :=
  congrFun ((frame _).signs_proper (core_motion mo)) _

def tableAndBit : Shapes C d → Tables C d × Bool :=
  Quotient.lift (fun p => (distances C d p,bit C d hn p)) (by
    intro p q mo
    exact Prod.ext (Subtype.ext (funext fun i => funext fun j => proper_distances mo i j))
      (bit_invariant C d hn mo))

theorem tableAndBit_bijective : Function.Bijective (tableAndBit C d hn) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y fun p q => ?_
    change (distances C d p, bit C d hn p) = (distances C d q, bit C d hn q) →
      orbit C d p = orbit C d q
    intro eq
    have tab := congrArg Subtype.val (Prod.mk.inj eq).1
    have all (i j : Sites n m) : ‖p.val i - p.val j‖^2 = ‖q.val i - q.val j‖^2 :=
      congrFun (congrFun tab i) j
    rcases Atlas.proper_or_neg all with same | opposite
    · exact (orbit_eq C d p q).mpr same
    have bad := bit_invariant C d hn (p := p) (q := reflect C d q) opposite
    exact (reflected_bit C d hn q (bad.symm.trans (Prod.mk.inj eq).2)).elim
  rintro ⟨⟨_,p,rfl⟩,b⟩
  by_cases eq : bit C d hn p = b
  · exact ⟨orbit C d p,Prod.ext rfl eq⟩
  have other : bit C d hn (reflect C d p) = b := by
    have diff := reflected_bit C d hn p
    revert diff eq
    generalize bit C d hn (reflect C d p) = u
    generalize bit C d hn p = v
    cases u <;> cases v <;> cases b <;> decide
  exact ⟨orbit C d (reflect C d p),Prod.ext (reflected_table C d p) other⟩

def tableEquiv : Shapes C d ≃ Tables C d × Bool :=
  Equiv.ofBijective _ (tableAndBit_bijective C d hn)

include hn

theorem tables : Nat.card (Shapes C d) = 2 * Nat.card (Tables C d) := by
  rw [Nat.card_congr (tableEquiv C d hn),Nat.card_prod]
  simp [mul_comm]

theorem table_count (hd : 5/2 < d) :
    Nat.card (Tables C d) = (2^m * Nat.card (Solutions C)) / 2 := by
  rw [← count C d hd,tables C d hn]
  omega

theorem tables_exact :
    Nat.card (Tables C (41/16)) = (2^m * Nat.card (Solutions C)) / 2 :=
  table_count C _ hn (by norm_num)

assert_kernel_only reflected_table
assert_kernel_only reflected_bit
assert_kernel_only tableAndBit_bijective
assert_kernel_only tableEquiv
assert_kernel_only tables
assert_kernel_only table_count
assert_kernel_only tables_exact
end
end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies.Multiplicity
