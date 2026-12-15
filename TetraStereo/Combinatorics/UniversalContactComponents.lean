import TetraStereo.Combinatorics.UniversalContactLock
import TetraStereo.Combinatorics.UniversalContactCount
import TetraStereo.Combinatorics.UniversalContactSolve

/-!
# The graph counts the path components of the actual spatial system

At the common value S, forget the signs of precisely the tips that
are flat. Two legal marks then represent the same path component
exactly when they agree on all remaining tips. A forced parity edge
correlates signs. Each component of the forced graph meeting a
remaining tip gives one independent bit, for labeled assignments.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan
open HexagonStrip Set
noncomputable section

variable {J E : Type} {l L M S : ℝ} {k : J → ℝ} {es : List E}
    {i j : E → J} {lo hi : E → ℝ} {A : E → Bool → Bool}

theorem spatial_equiv [Finite J] [Nonempty J] (peak : Peak k M)
    (hl : 0 < l) (hk : ∀ x, 0 < k x)
    (cut : S = common (min L (4-M)) k es i j lo hi)
    (rel : ∀ b, Parity.Legal es i j A b ↔ FitsBands es i j lo hi (4-M) k b S)
    (start : l ≤ S) :
    Nonempty (ZerothHomotopy (System l L k (Contacts es i j lo hi)) ≃
      Parity.Patterns es i j A (Live S k)) := by
  let R := System l L k (Contacts es i j lo hi)
  let Y := Parity.Patterns es i j A (Live S k)
  have legal (p : R) : Parity.Legal es i j A (signs p.val) :=
    (rel _).mpr (advances peak hl hk cut p.property (signs_marked _)).2.1
  let code : R → Y := fun p => ⟨fun x => signs p.val x.val,⟨signs p.val,legal p⟩,rfl⟩
  have same (p q : R) : code p = code q ↔ Joined p q := by
    rw [← joinedIn_iff_joined p.property q.property,
      live_motion peak hl hk cut p.property q.property]
    constructor
    · exact fun eq x hx => congrFun (congrArg Subtype.val eq) ⟨x,hx⟩
    exact fun h => Subtype.ext (funext fun x => h x.val x.property)
  let f : ZerothHomotopy R → Y :=
    Quotient.lift (s := pathSetoid R) code (fun p q h => (same p q).mpr h)
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y
    exact Quotient.inductionOn₂ x y fun p q h => Quotient.sound ((same p q).mp h)
  rintro ⟨_,b,rfl⟩
  obtain ⟨p,hp,_,m⟩ := cut_realizes peak hl hk cut start ((rel b.val).mp b.property)
  have nz := (advances peak hl hk cut hp m).2.2
  refine ⟨Quotient.mk (pathSetoid R) ⟨p,hp⟩,Subtype.ext ?_⟩
  exact funext fun x => m.recovers (nz x.val x.property)

theorem spatial_count [Finite J] [Nonempty J] (peak : Peak k M)
    (hl : 0 < l) (hk : ∀ x, 0 < k x)
    (cut : S = common (min L (4-M)) k es i j lo hi)
    (rel : ∀ b, Parity.Legal es i j A b ↔ FitsBands es i j lo hi (4-M) k b S)
    (start : (System l L k (Contacts es i j lo hi)).Nonempty) :
    Nat.card (ZerothHomotopy (System l L k (Contacts es i j lo hi))) =
      2 ^ Nat.card (Parity.Visible es i j A (Live S k)) := by
  obtain ⟨p,hp⟩ := start
  have info := advances peak hl hk cut hp (signs_marked _)
  obtain ⟨e⟩ := spatial_equiv peak hl hk cut rel info.1
  exact (Nat.card_congr e).trans (Parity.count (Live S k) ((rel _).mpr info.2.1))

namespace Data
variable {D : Data J E}

theorem labels (h : D.Listed) (v : D.Valid) {p q : (Fin 3 ⊕ J) → V}
    (hp : p ∈ D.region) (hq : q ∈ D.region) :
    JoinedIn D.region p q ↔ ∀ x, (D.S:ℝ) < 4-D.K x → signs p x = signs q x := by
  letI := h.finite
  letI := h.inhabited
  exact live_motion (v.peak h) v.pos v.hK D.common_real hp hq

theorem components (h : D.Listed) (v : D.Valid) (start : D.region.Nonempty) :
    Nat.card (ZerothHomotopy D.region) =
      2 ^ Nat.card (Parity.Visible D.es D.i D.j (D.flags D.S) (Live D.S D.K)) := by
  letI := h.finite
  letI := h.inhabited
  exact spatial_count (v.peak h) v.pos v.hK D.common_real (flags_iff h v D.S_top) start

end Data
assert_kernel_only spatial_equiv
assert_kernel_only spatial_count
assert_kernel_only Data.labels
assert_kernel_only Data.components
end
end TetraStereo.Combinatorics.Universal.Flip.Fan
