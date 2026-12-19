import TetraStereo.Combinatorics.UniversalRingNetworkCriterion

/-!
# Unregistered readings and the exact ambiguity set

Here different comparisons may use different atom correspondences.
The observations are only equalities of individual output labels.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex
noncomputable section

variable {I Y : Type} {bond : I → I → Prop} {D E F : Table I} {p : I → V}
  {m : Marking I} {read : Table I → Y} {a b : Perm I}

variable {X P : Set (Table I)} {K H G : Subgroup (Perm I)} {m' : Marking I}
  {C : Set (Set (Perm I))} {Y' : Type} {read' : Table I → Y'}

/-- The predicted equality at an address for a pose with mask S. -/
def hit (H : Subgroup (Perm I)) (S : Set (Perm I)) (a : Perm I) :=
  ∃ b ∈ H, a * b⁻¹ ∈ S

def agrees (K : Subgroup (Perm I)) (C : Set (Set (Perm I))) (H G : Subgroup (Perm I)) :=
  ∀ S ∈ C, ∀ a ∈ K, hit H S a ↔ hit G S a

def concordant (X : Set (Table I)) (read : Table I → Y) (read' : Table I → Y') :=
  ∀ E ∈ X, ∀ F ∈ X, read E = read F ↔ read' E = read' F

/-- Transferring equality to a coarser mask must use the *witness*
in H as the next address. The coarser mask may create new hits. -/
private theorem coarser (h : H ≤ K) {S T : Set (Perm I)} (sub : S ⊆ T)
    (id : (1 : Perm I) ∈ S) (closed : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T)
    (same : ∀ a ∈ K, hit H S a → hit G S a) (a : Perm I) :
    hit H T a → hit G T a := by
  rintro ⟨b,hb,eq⟩
  obtain ⟨c,hc,mv⟩ := same b (h hb) ⟨b,hb,by rw [mul_inv_cancel]; exact id⟩
  exact ⟨c,hc,by simpa only [mul_assoc,inv_mul_cancel_left] using closed _ eq _ (sub mv)⟩

theorem Panel.agrees_iff (panel : Panel X P) (h : H ≤ K) (g : G ≤ K) :
    agrees K (mask '' P) H G ↔ agrees K (mask '' X) H G := by
  refine ⟨?_,fun same S s => same S (image_mono panel.1 s)⟩
  rintro same _ ⟨F,f,rfl⟩ a _
  obtain ⟨E,e,sub⟩ := panel.2 F f
  have tst := same _ (mem_image_of_mem _ e)
  have one : (1 : Perm I) ∈ mask E := fun _ _ => rfl
  have mul : ∀ a ∈ mask F, ∀ b ∈ mask F, a * b ∈ mask F :=
    fun u hu v hv i j => (hu (v i) (v j)).trans (hv i j)
  exact ⟨coarser h sub one mul (fun x hx => (tst x hx).mp) a,
    coarser g sub one mul (fun x hx => (tst x hx).mpr) a⟩

private theorem across (w : Window bond p X) (hm : Marks bond m)
    (faith : Faithful m read) (faith' : Faithful m' read')
    (same : ∀ S ∈ mask '' X, ∀ a ∈ candidates bond p,
      hit (stabilizer m (table p)) S a → hit (stabilizer m' (table p)) S a)
    (e : E ∈ X) (f : F ∈ X) (eq : read E = read F) : read' E = read' F := by
  obtain ⟨g,hg,rfl⟩ := (faith _ _).mp eq
  have n := (w.real e).1
  have h := (reflects n g).mp (w.real f).1
  exact (response faith' n h).mpr
    (same _ (mem_image_of_mem _ e) _ (supported hm ⟨hg,h⟩) ((response faith n h).mp eq))

theorem ordinary_iff (w : Window bond p X) (hm : Marks bond m) (hm' : Marks bond m')
    (faith : Faithful m read) (faith' : Faithful m' read') :
    concordant X read read' ↔
      agrees (candidates bond p) (mask '' X) (stabilizer m (table p)) (stabilizer m' (table p)) := by
  constructor
  · rintro rel _ ⟨E,e,rfl⟩ a ha
    have n := (w.real e).1
    exact (response faith n ha.2).symm.trans
      ((rel _ e _ (w.copies a ha E e)).trans (response faith' n ha.2))
  intro same _ e _ f
  exact ⟨across w hm faith faith' (fun s hs a ha => (same s hs a ha).mp) e f,
    across w hm' faith' faith (fun s hs a ha => (same s hs a ha).mpr) e f⟩

/-- Finite data tested against a proposed stabilizer. -/
def fits (K : Subgroup (Perm I)) (P : Set (Table I)) (read : Table I → Y)
    (G : Subgroup (Perm I)) :=
  ∀ E ∈ P, ∀ a ∈ K, read E = read (relabel a E) ↔ hit G (mask E) a

theorem fits_iff (w : Window bond p X) (panel : Panel X P)
    (hm : Marks bond m) (hm' : Marks bond m') (faith : Faithful m read) :
    fits (candidates bond p) P read (stabilizer m' (table p)) ↔
      concordant X read (orbit m') := by
  rw [ordinary_iff w hm hm' faith (orbit_faithful m'),
    ← panel.agrees_iff (supported hm) (supported hm')]
  constructor
  · rintro h _ ⟨E,e,rfl⟩ a ha
    exact (response faith (w.real (panel.1 e)).1 ha.2).symm.trans (h E e a ha)
  exact fun h E e a ha => (response faith (w.real (panel.1 e)).1 ha.2).trans
    (h _ (mem_image_of_mem _ e) a ha)

assert_kernel_only Panel.agrees_iff
assert_kernel_only ordinary_iff
assert_kernel_only fits_iff

end
end TetraStereo.Combinatorics.RingBoundary.Network
