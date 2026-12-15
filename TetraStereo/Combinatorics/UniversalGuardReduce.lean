import TetraStereo.Combinatorics.UniversalGuardAudit
import TetraStereo.Combinatorics.UniversalGuardPanel

/-!
# A small subfamily of the algebraic bank tests every partial table

Rows in the bank come from the metered extractor. Selecting a small
subfamily here is an existence theorem, with no charge for pruning
included in the bank construction cost.
-/
namespace TetraStereo.Combinatorics.Universal.Guard.Audit
open Design Choice HexagonCage.Runtime
open scoped Classical

variable {X P W : Type}

def stored (rows : List (Row P W)) : Set (P → ℝ) :=
  {u | ∃ row ∈ rows, ∃ b r, row.read b = some r ∧ States r u}

noncomputable def profile (F : Family X P W) (u : P → ℝ) (w : W) :=
  decide (possible F u w)

theorem profile_iff (F : Family X P W) (u : P → ℝ) (w : W) (b : Bool) :
    profile F u w = b ↔ (possible F u w ↔ b = true) := by
  cases b <;> simp [profile]

theorem matches_iff (F : Family X P W) (D : Formula P) (T : Table W)
    (u : P → ℝ) (hu : D.Holds u) :
    Panel.Matches (profile F) T u ↔ fits F D T u := by
  simp only [Panel.Matches,profile_iff,fits,hu,true_and]

variable [DecidableEq X] [DecidableEq P]
  {xs : List X} {ps : List P} {ws : List W} (F : Family X P W) (D : Formula P)
  (hx : ∀ i, i ∈ xs) (hp : ∀ i, i ∈ ps) (hw : ∀ i, i ∈ ws)

theorem stored_iff (xs : List X) (ps : List P) (ws : List W) (u : P → ℝ) :
    u ∈ stored (bank xs ps ws F D).out ↔
      ∃ w ∈ ws, ∃ b r, (build xs ps F D w).out.read b = some r ∧ States r u := by
  simp only [stored,Set.mem_setOf_eq,bank,emit]
  constructor
  · rintro ⟨row,hr,ok⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    exact ⟨w,hw,ok⟩
  rintro ⟨w,hw,ok⟩
  exact ⟨_,List.mem_map_of_mem hw,ok⟩

include hp

theorem valid {u : P → ℝ} (h : u ∈ stored (bank xs ps ws F D).out) :
    D.Holds u ∧ ∀ i, IsAlgebraic ℚ (u i) := by
  obtain ⟨w,_,b,r,e,hs⟩ := (stored_iff F D xs ps ws u).mp h
  rw [read] at e
  obtain ⟨tags,v,hv,ok⟩ := extract_some hp e
  have cov : ∀ i, i ∈ r.map Prod.fst := by rwa [tags]
  rw [← States.unique hs hv cov] at ok
  exact ⟨ok.1,hs.algebraic cov⟩

/-- Repeated words in the enumeration do not create new designs. -/
theorem stored_size [Fintype W] (xs : List X) (ws : List W) :
    (stored (bank xs ps ws F D).out).Finite ∧
    (stored (bank xs ps ws F D).out).ncard ≤ 2 * Fintype.card W := by
  let S := stored (bank xs ps ws F D).out
  have slots (u : ↥S) : ∃ i : W × Bool, ∃ r,
      (build xs ps F D i.1).out.read i.2 = some r ∧ States r u.val := by
    obtain ⟨w,_,b,r,e,h⟩ := (stored_iff F D xs ps ws u.val).mp u.property
    exact ⟨(w,b),r,e,h⟩
  choose slot pin eq hs using slots
  have inj : Function.Injective slot := by
    intro u v e
    have ru := eq u
    rw [e] at ru
    have same := Option.some.inj (ru.symm.trans (eq v))
    have tag := eq v
    rw [read] at tag
    have cov : ∀ i, i ∈ (pin v).map Prod.fst := by rw [(extract_some hp tag).1]; exact hp
    have a := hs u
    rw [same] at a
    exact Subtype.ext (States.unique a (hs v) cov)
  have fin : Finite ↥S := Finite.of_injective slot inj
  have bound := Nat.card_le_card_of_injective slot inj
  refine ⟨Set.finite_coe_iff.mp fin, ?_⟩
  simpa only [Nat.card_coe_set_eq,Fintype.card_prod,Nat.card_eq_fintype_card,
    Fintype.card_bool,mul_comm] using bound

include hx hw

/-- Every literal occurring anywhere in the real domain already occurs
in the decoded bank, even when it occurs at no rational point. -/
theorem covers (u : P → ℝ) (hu : D.Holds u) (w : W) :
    ∃ v ∈ stored (bank xs ps ws F D).out, profile F v w = profile F u w := by
  let b := profile F u w
  obtain ⟨r,e,uniq,ok⟩ := (record_iff F D hx hp w b).mp
    ⟨u,hu,(profile_iff F u w b).mp rfl⟩
  obtain ⟨v,hv⟩ := uniq.exists
  exact ⟨v,(stored_iff F D xs ps ws v).mpr ⟨w,hw w,b,r,e,hv⟩,
    (profile_iff F v w b).mpr (ok v hv).1.2⟩

/-- Same selected algebraic designs for all partial tables. -/
theorem compress [Fintype W] :
    ∃ t : Finset (P → ℝ), t.card ≤ max 2 (Fintype.card W) ∧
      (∀ u ∈ t, u ∈ stored (bank xs ps ws F D).out ∧ D.Holds u ∧
        ∀ i, IsAlgebraic ℚ (u i)) ∧
      ∀ T : Table W, ((∀ u, D.Holds u → fits F D T u) ↔ ∀ u ∈ t, fits F D T u) := by
  obtain ⟨t,h,bound⟩ := Panel.small (stored (bank xs ps ws F D).out) (profile F)
  have safe (u) (hu : u ∈ t) := valid F D hp (h.1 u hu)
  have full : Panel.Captures {u | D.Holds u} (profile F) t := by
    refine ⟨fun u hu => (safe u hu).1, ?_⟩
    intro u hu w
    obtain ⟨v,hv,e⟩ := covers F D hx hp hw u hu w
    obtain ⟨z,hz,k⟩ := h.2 v hv w
    exact ⟨z,hz,k.trans e⟩
  refine ⟨t,bound,fun u hu => ⟨h.1 u hu,safe u hu⟩, ?_⟩
  intro T
  refine ⟨fun all u hu => all u (safe u hu).1, ?_⟩
  intro test u hu
  apply (matches_iff F D T u hu).mp
  exact (Panel.universal full T).mpr
    (fun v hv => (matches_iff F D T v (safe v hv).1).mpr (test v hv)) u hu

assert_kernel_only valid
assert_kernel_only stored_size
assert_kernel_only covers
assert_kernel_only compress
end TetraStereo.Combinatorics.Universal.Guard.Audit
