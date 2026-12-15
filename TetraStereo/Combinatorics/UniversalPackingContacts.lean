import TetraStereo.Combinatorics.UniversalPackingNonacute

/-!
# Closed contacts from equality at the active thresholds

For a finite family of rational squared-distance comparisons, ask the
order to cover the equalities at the original solution. The remaining
signs persist in an open neighborhood. No positive margin at all
contacts is needed.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology
variable {I : Type}

structure Reading (I : Type) where
  i : I
  j : I
  t : ℚ

def Reading.gap (r : Reading I) (p : I → V) := ‖p r.i-p r.j‖^2 - (r.t : ℝ)

def Reading.same (r : Reading I) (p q : I → V) :=
  (r.gap p < 0 ↔ r.gap q < 0) ∧ (r.gap p = 0 ↔ r.gap q = 0) ∧
    (0 < r.gap p ↔ 0 < r.gap q)

namespace Net
variable (G : Net I)

def Covers (p : I → V) (R : List (Reading I)) : Prop :=
  ∀ r ∈ R, r.gap p = 0 → r.i = r.j ∨ G.edge r.i r.j

private theorem sign_open (p : I → V) (r : Reading I) :
    ∀ᶠ q in 𝓝 p, r.gap p ≠ 0 → r.same p q := by
  have c : Continuous r.gap := by unfold Reading.gap; fun_prop
  rcases lt_trichotomy (r.gap p) 0 with h|h|h
  · filter_upwards [c.continuousAt.eventually (gt_mem_nhds h)] with q hq
    exact fun _ => ⟨iff_of_true h hq,iff_of_false h.ne hq.ne,iff_of_false h.not_gt hq.not_gt⟩
  · exact Eventually.of_forall fun q k => (k h).elim
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds h)] with q hq
  exact fun _ => ⟨iff_of_false h.not_gt hq.not_gt,iff_of_false h.ne' hq.ne',iff_of_true h hq⟩

theorem contacts_near {p : I → V} (m : G.Lengths p) {R : List (Reading I)}
    (h : G.Covers p R) :
    ∀ᶠ q in 𝓝 p, G.Lengths q → ∀ r ∈ R, r.same p q := by
  have stable : ∀ᶠ q in 𝓝 p, ∀ r ∈ R, r.gap p ≠ 0 → r.same p q :=
    R.finite_toSet.eventually_all.mpr fun r _ => sign_open p r
  filter_upwards [stable] with q g
  intro l r hr
  by_cases z : r.gap p = 0
  · have eq : r.gap p = r.gap q := by
      unfold Reading.gap
      rcases h r hr z with e|e
      · simp [e]
      rw [m _ _ e,l _ _ e]
    simp [Reading.same,eq]
  exact g r hr z

variable [DecidableRel G.edge] [DecidableEq I] [Fintype I]

theorem contact_order {p : I → V} (ip : Function.Injective p) (m : G.Lengths p)
    {R : List (Reading I)} (h : G.Covers p R)
    {xs : List I} (nd : xs.Nodup) (full : ∀ i, i ∈ xs) (ok : G.Independent p xs)
    {U : Set (I → V)} (o : IsOpen U) (u : p ∈ U) :
    ∃ z, G.Witness U xs z ∧ ∀ r ∈ R, r.same p (reconstruct (G.rows xs) z) := by
  obtain ⟨W,sub,op,mem⟩ := mem_nhds_iff.mp (G.contacts_near m h)
  obtain ⟨z,a,b,c,d,⟨v,w⟩,inj,f,g,k⟩ :=
    G.witness_of_order ip m nd full ok (o.inter op) ⟨u,mem⟩
  exact ⟨z,⟨a,b,c,d,v,inj,f,g,k⟩,sub w f⟩

theorem contact_witness {p : I → V} (ip : Function.Injective p) (m : G.Lengths p)
    {R : List (Reading I)} (h : G.Covers p R) (ha : G.Nonacute p)
    {U : Set (I → V)} (o : IsOpen U) (u : p ∈ U) :
    ∃ xs z, G.Witness U xs z ∧ ∀ r ∈ R, r.same p (reconstruct (G.rows xs) z) := by
  obtain ⟨_,xs,nd,full,lt⟩ := height_order ip
  exact ⟨xs,G.contact_order ip m h nd full (G.independent_of_height ha lt) o u⟩

assert_kernel_only contacts_near
assert_kernel_only contact_order
assert_kernel_only contact_witness
end Net
end
end TetraStereo.Combinatorics.Universal.Packing
