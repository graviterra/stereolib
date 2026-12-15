import TetraStereo.Combinatorics.UniversalChoicePath

/-! # One exact feasible record in every nonempty piece of a finite cover -/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell
variable {α β : Type}
open Energy Energy.ComponentCount Set

def freeze (i : α) (c : Formula (α ⊕ Unit)) :=
  endpointF (fun _ : Unit => (0 : Expr α)) i (c.rename Sum.swap)

theorem freeze_domain (i : α) (c : Formula (α ⊕ Unit)) :
    domain (freeze i c) = fibre c (fun _ => 0) := by
  ext x
  change (freeze i c).Holds x ↔ _
  rw [freeze,endpointF_iff]
  simp only [fibre,mem_setOf_eq,Formula.holds_rename]
  have eq : Sum.elim (fun _ : Unit => (0 : ℝ)) x ∘ Sum.swap = Sum.elim x (fun _ => 0) := by
    funext j; cases j <;> rfl
  simp [eq]

variable [DecidableEq α] {xs : List α} {f : Formula α}

def pieces (xs : List α) (f : Formula α) : List (Formula α) :=
  match xs with
  | [] => [f]
  | i :: _ => (cover () xs (f.rename Sum.inl)).map (freeze i)

theorem pieces_spec (full : ∀ i, i ∈ xs) (f : Formula α) :
    (∀ g ∈ pieces xs f, domain g ⊆ domain f ∧ IsPreconnected (domain g)) ∧
    (∀ x ∈ domain f, ∃ g ∈ pieces xs f, x ∈ domain g) := by
  cases xs with
  | nil =>
    refine ⟨?_,fun x hx => ⟨f,List.mem_singleton_self _,hx⟩⟩
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    refine ⟨Subset.rfl,Set.Subsingleton.isPreconnected ?_⟩
    intro x _ y _
    funext j
    exact (List.not_mem_nil (full j)).elim
  | cons i is =>
    have h := cover_spec () (f.rename Sum.inl) (i::is) (fun _ => 0) full
    have sub := h.sound
    have comp := h.complete
    rw [lift_domain] at sub comp
    constructor
    · intro g hg
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hg
      rw [freeze_domain]
      exact ⟨sub _ hc,h.pieces _ hc⟩
    intro x hx
    obtain ⟨c,hc,hx⟩ := comp x hx
    exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,by rwa [freeze_domain]⟩

def samples (xs : List α) (f : Formula α) :=
  (pieces xs f).filterMap (extract xs)

theorem samples_sound (full : ∀ i, i ∈ xs) {r : Record α} (hr : r ∈ samples xs f) :
    verify xs f r = true := by
  obtain ⟨g,hg,e⟩ := List.mem_filterMap.mp hr
  obtain ⟨tags,x,hx,hg'⟩ := extract_some full e
  exact (verify_iff full f r).mpr ⟨tags,x,hx,((pieces_spec full f).1 _ hg).1 hg'⟩

variable [Fintype α]

theorem local_paths (full : ∀ i, i ∈ xs) (f : Formula α) :
    LocPathConnectedSpace (domain f) := by
  rw [← lift_domain f (fun _ : Unit => 0)]
  exact fibre_locPath xs _ full _

theorem samples_cover (full : ∀ i, i ∈ xs) {y : α → ℝ} (hy : f.Holds y) :
    ∃ r ∈ samples xs f, (block xs f r).Holds y := by
  obtain ⟨g,hg,hy'⟩ := (pieces_spec full f).2 y hy
  obtain ⟨sub,pre⟩ := (pieces_spec full f).1 g hg
  cases e : extract xs g with
  | none => exact False.elim ((extract_none full _).mp e ⟨y,hy'⟩)
  | some r =>
    obtain ⟨tags,x,hx,hg'⟩ := extract_some full e
    haveI := local_paths full f
    exact ⟨r,List.mem_filterMap.mpr ⟨g,hg,e⟩,(block_iff full tags hx (sub hg') y).mpr
      ((joinedIn_iff_component (sub hg') hy).mpr (pre.subset_connectedComponentIn hg' sub hy'))⟩

assert_kernel_only freeze_domain
assert_kernel_only pieces_spec
assert_kernel_only samples_sound
assert_kernel_only local_paths
assert_kernel_only samples_cover
end TetraStereo.Combinatorics.Universal.Choice
