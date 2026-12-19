import TetraStereo.Combinatorics.UniversalRingNetworkPanel
import TetraStereo.Combinatorics.UniversalRingNetworkRefine

/-!
# Exactly when a common atom correspondence recovers the hidden group

The stronger observation is a yes/no question about a collection of
pairs. The same allowed permutation must carry the first table of
every pair to the second. No permutation is returned.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex
noncomputable section

variable {I Y : Type} {bond : I → I → Prop} {D E F : Table I} {p : I → V}
  {m : Marking I} {read : Table I → Y} {a b : Perm I}

variable {X P : Set (Table I)} {K : Subgroup (Perm I)}

theorem supported (hm : Marks bond m) :
    stabilizer m (table p) ≤ candidates bond p := by
  intro g h
  refine ⟨fun i j => ?_,h.2⟩
  rw [← hm,← hm,h.1.2 i j]

/-- The part of the candidate group fixing every available shape. -/
def blind (K : Subgroup (Perm I)) (X : Set (Table I)) : Subgroup (Perm I) where
  carrier := {g | g ∈ K ∧ ∀ E ∈ X, g ∈ mask E}
  one_mem' := ⟨K.one_mem,fun _ _ _ _ => rfl⟩
  mul_mem' := by
    intro g k a b
    exact ⟨K.mul_mem a.1 b.1,fun E e i j =>
      (a.2 E e (k i) (k j)).trans (b.2 E e i j)⟩
  inv_mem' := by
    intro g a
    exact ⟨K.inv_mem a.1,fun E e i j => by
      simpa using (a.2 E e (g⁻¹ i) (g⁻¹ j)).symm⟩

def common (m : Marking I) (R : Set (Table I × Table I)) : Prop :=
  ∃ g, Allowed m g ∧ ∀ t ∈ R, relabel g t.1 = t.2

def test (D : Table I) (P : Set (Table I)) (a : Perm I) :=
  insert (D,D) ((fun E => (E,relabel a E)) '' P)

def solve (K : Subgroup (Perm I)) (D : Table I) (P : Set (Table I))
    (r : Set (Table I × Table I) → Prop) :=
  {a | a ∈ K ∧ r (test D P a)}

theorem valid_test (panel : Panel X P) (fin : P.Finite) (hd : D ∈ X)
    (ok : ∀ E ∈ X, relabel a E ∈ X) :
    (test D P a).Finite ∧ test D P a ⊆ X ×ˢ X := by
  refine ⟨(fin.image _).insert _,?_⟩
  rintro _ (rfl|⟨E,e,rfl⟩)
  · exact ⟨hd,hd⟩
  exact ⟨panel.1 e,ok E (panel.1 e)⟩

/-- No free pose required. The observed answer is precisely the set
product N H, with N the persistent kernel and H the hidden stabilizer. -/
theorem solve_iff (panel : Panel X P) (hm : Marks bond m) :
    a ∈ solve (candidates bond p) (table p) P (common m) ↔
      ∃ b ∈ stabilizer m (table p), a * b⁻¹ ∈ blind (candidates bond p) X := by
  constructor
  · rintro ⟨ha,b,hb,t⟩
    have h : b ∈ stabilizer m (table p) :=
      ⟨hb,(relabel_iff _ _).mp (t _ (mem_insert _ _))⟩
    refine ⟨b,h,(candidates bond p).mul_mem ha
      ((candidates bond p).inv_mem (supported hm h)),(panel.intersection _).mp ?_⟩
    intro E e
    exact match_iff.mp (t _ (mem_insert_of_mem _ (mem_image_of_mem _ e))).symm
  rintro ⟨b,hb,n⟩
  have ha := (candidates bond p).mul_mem n.1 (supported hm hb)
  rw [inv_mul_cancel_right] at ha
  refine ⟨ha,b,hb.1,?_⟩
  rintro _ (rfl|⟨E,e,rfl⟩)
  · exact (relabel_iff _ _).mpr hb.2
  exact (match_iff.mpr (n.2 E (panel.1 e))).symm

theorem solve_exact (panel : Panel X P) (hm : Marks bond m)
    (h : blind (candidates bond p) X ≤ stabilizer m (table p)) :
    solve (candidates bond p) (table p) P (common m) =
      (stabilizer m (table p) : Set (Perm I)) := by
  ext a
  rw [solve_iff panel hm]
  constructor
  · rintro ⟨b,hb,n⟩
    simpa only [inv_mul_cancel_right] using (stabilizer m (table p)).mul_mem (h n) hb
  intro ha
  exact ⟨a,ha,by rw [mul_inv_cancel]; exact Subgroup.one_mem _⟩

/-- If even one motion remains invisible, two genuine markings with
different groups agree on ALL joint tests, including infinite ones. -/
theorem hidden_pair (near : X ⊆ cell (table p))
    (hn : a ∈ blind (candidates bond p) X) (ne : a ≠ 1) :
    ∃ m m' : Marking I, Marks bond m ∧ Marks bond m' ∧
      stabilizer m (table p) ≠ stabilizer m' (table p) ∧
      ∀ R ⊆ X ×ˢ X, common m R ↔ common m' R := by
  obtain ⟨u,v,hu,hv,diff,matchers,le⟩ := orbit_refinement
    (show blind (candidates bond p) X ≤ candidates bond p from fun _ h => h.1) hn ne
  refine ⟨u,v,hu,hv,diff,fun R sub => ?_⟩
  by_cases ex : R.Nonempty
  · obtain ⟨⟨E,F⟩,t⟩ := ex
    have lift (w : Marking I) (g : Perm I) (ok : Allowed w g)
        (good : ∀ z ∈ R, relabel g z.1 = z.2) : g ∈ stabilizer w (table p) := by
      have eq : relabel g E = F := good _ t
      exact ⟨ok,(reflects (near (sub t).1) g).mp (eq.symm ▸ near (sub t).2)⟩
    constructor
    · rintro ⟨g,ok,good⟩
      obtain ⟨k,hk,n⟩ := matchers g (lift u g ok good)
      exact ⟨k,hk.1,fun z r => (match_iff.mpr (n.2 _ (sub r).1)).symm.trans (good z r)⟩
    rintro ⟨g,ok,good⟩
    exact ⟨g,(le (lift v g ok good)).1,good⟩
  exact iff_of_true ⟨_,Allowed.refl u,fun z r => (ex ⟨z,r⟩).elim⟩
    ⟨_,Allowed.refl v,fun z r => (ex ⟨z,r⟩).elim⟩

assert_kernel_only supported
assert_kernel_only valid_test
assert_kernel_only solve_iff
assert_kernel_only solve_exact
assert_kernel_only hidden_pair

end
end TetraStereo.Combinatorics.RingBoundary.Network
