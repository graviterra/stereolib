import TetraStereo.Combinatorics.UniversalMolClarPhysicalQuantized

/-! # An explicit optimal probe at every separating edge

Take an edge in P or Q absent from R and S. Use X on that
edge and Z on the other two partners of its right endpoint.
This four-site star attains the full two-X variation and the
global real Pauli bound with a fixed signed contrast.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Inertia Letter Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [DecidableEq I] {E : I → I → Prop} {P Q R S : Drawing E}
  {i j : I}

def spokes (R S : Drawing E) (i j : I) : Quantum.Word (Sites I) :=
  pulse (.inr i) (.inl j) (.inl (R.val i)) (.inl (S.val i))

def footprint (R S : Drawing E) (i j : I) : Finset (Sites I) :=
  quartet (.inr i) (.inl j) (.inl (R.val i)) (.inl (S.val i))

theorem spoke_letter (R S : Drawing E) (i j : I) (k) : spokes R S i j k ≠ Y := pulse_real _ _ _ _ k

theorem edge_xmask (i j : I) : edgeAxes i j = xmask (.inr i) (.inl j) := by
  funext k
  cases k <;> simp [edgeAxes,xmask]

theorem spoke_mask (R S : Drawing E) (i j : I) :
    masked (footprint R S i j) (edgeAxes i j) = spokes R S i j := by
  rw [footprint,edge_xmask,quartet_word]
  rfl

theorem turned (m : P.val i = j) :
    Star.accepts P.val (turn (.inr i) (.inl j) (Star.anchor I)) := by
  intro k
  by_cases e : k = i
  · subst k
    simp [turn,Bonds.flipped,Star.anchor,m]
  simp [turn,Bonds.flipped,Star.anchor,←m,P.val.injective.ne e,e]

omit [DecidableEq I] in
theorem leaves (n : ¬used R S i j) :
    outside (.inr i) (.inl j) (.inl (R.val i)) ∧
    outside (.inr i) (.inl j) (.inl (S.val i)) := by
  simp [used] at n
  simp [outside,n]

theorem positive_twist (m : used P Q i j) (n : ¬used R S i j) :
    ∃ x, Twist P Q (.inr i) (.inl j) x ∧ colour (.inl (R.val i)) (.inl (S.val i)) x = 1 := by
  rcases m with m|m
  · refine ⟨turn (.inr i) (.inl j) (Star.anchor I),⟨turned m,?_⟩,?_⟩
    · rw [turn_twice]
      exact Star.anchor_fits _
    simp [used] at n
    simp [colour,turn,n,Star.anchor,Inertia.sign]
  exact ⟨Star.anchor I,⟨Star.anchor_fits _,turned m⟩,by simp [colour,Star.anchor,Inertia.sign]⟩

theorem negative_twist (n : ¬used R S i j) {y : Bits I} (t : Twist R S (.inr i) (.inl j) y) :
    colour (.inl (R.val i)) (.inl (S.val i)) y = -1 := by
  simp [used] at n
  have e : y (.inl (S.val i)) = y (.inr i) := by simpa [turn,n.2] using t.2.at_site i
  rw [colour,t.1.at_site,e]
  cases y (.inr i) <;> simp [Inertia.sign]

variable [Fintype I]

theorem signed_turn (i j : I) :
    Bonds.signed (flipWord (xx (.inr i) (.inl j)) (Star.anchor I)) = -1 := by
  rw [xx_flip,Bonds.signed,←mul_prod_erase _ _ (mem_univ j)]
  rw [prod_eq_one (fun k hk => by simp [turn,Star.anchor,(mem_erase.mp hk).1])]
  simp [turn,Star.anchor]

omit [DecidableEq I] in
theorem collision.leaf_ne (f : collision P Q R S) (m : used P Q i j) (n : ¬used R S i j) :
    R.val i ≠ S.val i := by
  intro e
  obtain ⟨a,b⟩ := (f.doubled i (R.val i)).mpr ⟨rfl,e.symm⟩
  exact n (Or.inl (m.elim (fun u => a.symm.trans u) (fun u => b.symm.trans u)))

theorem collision.star_size (f : collision P Q R S) (m : used P Q i j) (n : ¬used R S i j) :
    (footprint R S i j).card = 4 :=
  quartet_size (by simp) (leaves n).1 (leaves n).2 (Sum.inl_injective.ne (f.leaf_ne m n))

theorem collision.star (f : collision P Q R S) (m : used P Q i j) (n : ¬used R S i j) :
    Physical.contrast (ray P Q R S) (ray R S P Q) (matrix (spokes R S i j)) =
      -2 * (Star.overlap P.val Q.val : ℂ) := by
  obtain ⟨x,t,u⟩ := positive_twist m n
  obtain ⟨y,v⟩ := f.touches t
  have l := negative_twist n v
  have g : collision R S P Q := Eq.symm f
  have r : joined R S (.inl (R.val i)) (.inl (S.val i)) :=
    fun _ z => (z.1 i).trans (z.2 i).symm
  have c : Star.Connected P.val Q.val (xx (.inr i) (.inl j)) := (twist_iff ..).mp ⟨x,t⟩
  obtain ⟨a,b⟩ := leaves n
  have ne : (.inl (R.val i) : Sites I) ≠ .inl (S.val i) := Sum.inl_injective.ne (f.leaf_ne m n)
  rw [ray,ray,spokes,transition _ _ _ _ _ (xz_symmetric (pulse_real _ _ _ _)),
    pulse_transition a b ne (g.join r) t,pulse_transition a b ne r v,←f.bare,
    c.bare_formula,signed_turn,u,l]
  ring

assert_kernel_only spoke_mask
assert_kernel_only collision.star_size
assert_kernel_only collision.star
end
end TetraStereo.Clar.Physical
