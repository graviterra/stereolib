import TetraStereo.Combinatorics.UniversalDesignTable

/-!
# Finite tests for every partial table at once

A universal question can only detect whether some individual observation
fails. The allowed set may be infinite and can already be restricted to
algebraic parameters. A representative of each observed bit suffices.
Removing redundant representatives improves the bound to one per word
when there are at least two words.
-/
namespace TetraStereo.Combinatorics.Universal.Guard.Panel
variable {α W : Type}

def Captures (s : Set α) (f : α → W → Bool) (t : Finset α) : Prop :=
  (∀ a ∈ t, a ∈ s) ∧ ∀ a ∈ s, ∀ w, ∃ x ∈ t, f x w = f a w

def Matches (f : α → W → Bool) (T : Design.Table W) (a : α) : Prop :=
  ∀ w b, T w = some b → f a w = b

theorem universal {s : Set α} {f : α → W → Bool} {t : Finset α}
    (h : Captures s f t) (T : Design.Table W) :
    (∀ a ∈ s, Matches f T a) ↔ ∀ x ∈ t, Matches f T x := by
  refine ⟨fun all x hx => all x (h.1 x hx), ?_⟩
  intro all a ha w b hb
  obtain ⟨x,hx,he⟩ := h.2 a ha w
  exact he.symm.trans (all x hx w b hb)

/-- A table with one observed word detects any omitted bit. -/
theorem universal_iff (s : Set α) (f : α → W → Bool) (t : Finset α)
    (sub : ∀ x ∈ t, x ∈ s) :
    Captures s f t ↔ ∀ T, ((∀ a ∈ s, Matches f T a) ↔ ∀ x ∈ t, Matches f T x) := by
  classical
  refine ⟨universal, fun all => ⟨sub, ?_⟩⟩
  intro a ha w
  by_contra! miss
  let T : Design.Table W := fun i => if i = w then some (!f a w) else none
  have e : ∀ x ∈ t, Matches f T x := by
    intro x hx i b hb
    by_cases h : i = w
    · subst i
      have eq : (!f a w) = b := by simpa [T] using hb
      rw [← eq]
      have ne := miss x hx
      cases h₁ : f x w <;> cases h₂ : f a w <;> simp_all
    · simp [T,h] at hb
  have bad := (all T).mpr e a ha w (!f a w) (by simp [T])
  cases h : f a w <;> simp [h] at bad

/-- Once no further deletions are possible, each remaining row owns
a literal with no other representative in the selected set. -/
theorem private_word [DecidableEq α] {s : Set α} {f : α → W → Bool} {t : Finset α}
    (h : Captures s f t) (minimal : ∀ x ∈ t, ¬ Captures s f (t.erase x))
    (x : α) (hx : x ∈ t) :
    ∃ w, ∀ y ∈ t, f y w = f x w → y = x := by
  by_contra! others
  refine minimal x hx ⟨fun y hy => h.1 y (Finset.mem_of_mem_erase hy), ?_⟩
  intro a ha w
  obtain ⟨y,hy,e⟩ := h.2 a ha w
  by_cases eq : y = x
  · subst y
    obtain ⟨z,hz,k,ne⟩ := others w
    exact ⟨z,Finset.mem_erase.mpr ⟨ne,hz⟩,k.trans e⟩
  exact ⟨y,Finset.mem_erase.mpr ⟨eq,hy⟩,e⟩

/-- With three or more rows, private words must be distinct. A third
row agrees with at least one of two opposite bits at the same word. -/
theorem irredundant [Fintype W] [DecidableEq α] {s : Set α} {f : α → W → Bool}
    {t : Finset α} (h : Captures s f t) (minimal : ∀ x ∈ t, ¬ Captures s f (t.erase x)) :
    t.card ≤ max 2 (Fintype.card W) := by
  by_cases few : t.card ≤ 2
  · exact few.trans (le_max_left _ _)
  have own (x : ↥t) : ∃ w, ∀ y ∈ t, f y w = f x.val w → y = x.val :=
    private_word h minimal _ x.property
  choose word unique using own
  have inj : Function.Injective word := by
    intro x y e
    by_contra ne
    have diff : y.val ≠ x.val := fun g => ne (Subtype.ext g.symm)
    have lt : ({x.val,y.val} : Finset α).card < t.card := by
      have h₂ := Finset.card_insert_le x.val ({y.val} : Finset α)
      rw [Finset.card_singleton] at h₂
      exact lt_of_le_of_lt h₂ (lt_of_not_ge few)
    obtain ⟨z,hz,out⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at out
    have a : f y.val (word x) ≠ f x.val (word x) :=
      fun g => diff (unique x _ y.property g)
    have b : f z (word x) ≠ f x.val (word x) := fun g => out.1 (unique x _ hz g)
    have c : f z (word x) ≠ f y.val (word x) := by
      rw [e]
      exact fun g => out.2 (unique y _ hz g)
    cases hx : f x.val (word x) <;> cases hy : f y.val (word x) <;>
      cases hw : f z (word x) <;> simp [hx,hy,hw] at a b c
  have bound := Fintype.card_le_of_injective word inj
  rw [Fintype.card_coe] at bound
  exact bound.trans (le_max_right _ _)

theorem small [Fintype W] (s : Set α) (f : α → W → Bool) :
    ∃ t : Finset α, Captures s f t ∧ t.card ≤ max 2 (Fintype.card W) := by
  classical
  let L := {i : W × Bool // ∃ a ∈ s, f a i.1 = i.2}
  have rep (i : L) : ∃ a ∈ s, f a i.val.1 = i.val.2 := i.property
  choose row valid val using rep
  let init := Finset.univ.image row
  have start : Captures s f init := by
    constructor
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact valid i
    intro a ha w
    let i : L := ⟨(w,f a w),a,ha,rfl⟩
    exact ⟨row i,Finset.mem_image_of_mem _ (Finset.mem_univ i),val i⟩
  have can : ∃ n, ∃ t : Finset α, t.card = n ∧ Captures s f t := ⟨_,_,rfl,start⟩
  obtain ⟨t,eq,h⟩ := Nat.find_spec can
  refine ⟨t,h,irredundant h ?_⟩
  intro x hx good
  have le := Nat.find_min' can ⟨t.erase x,rfl,good⟩
  rw [← eq] at le
  exact (Finset.card_erase_lt_of_mem hx).not_ge le

theorem no_words [IsEmpty W] (s : Set α) (f : α → W → Bool) :
    Captures s f ∅ := by
  exact ⟨fun a ha => False.elim ((Finset.notMem_empty a) ha),
    fun _ _ w => isEmptyElim w⟩

/-- The entire cube needs only two universal tests, independent of dimension. -/
theorem antipodes (W : Type) :
    ∃ t : Finset (W → Bool), Captures Set.univ id t ∧ t.card ≤ 2 := by
  classical
  let t : Finset (W → Bool) := {fun _ => false, fun _ => true}
  refine ⟨t,⟨fun _ _ => Set.mem_univ _, ?_⟩, ?_⟩
  · intro a _ w
    refine ⟨fun _ => a w, ?_, rfl⟩
    cases a w <;> simp [t]
  simpa only [Finset.card_singleton] using
    Finset.card_insert_le (fun _ : W => false) ({fun _ => true} : Finset (W → Bool))

/-- Every row is forced for a family consisting of the unit vectors. -/
theorem one_hot [Fintype W] [DecidableEq W] (t : Finset W)
    (h : Captures Set.univ (fun i w : W => decide (i = w)) t) :
    t.card = Fintype.card W := by
  have all : t = Finset.univ := by
    ext i
    obtain ⟨x,hx,e⟩ := h.2 i (Set.mem_univ i) i
    have g : x = i := by simpa using e
    exact iff_of_true (g ▸ hx) (Finset.mem_univ i)
  rw [all,Finset.card_univ]

theorem one_word (t : Finset Bool)
    (h : Captures Set.univ (fun i (_ : Unit) => i) t) : t.card = 2 := by
  have all : t = Finset.univ := by
    ext i
    obtain ⟨x,hx,e⟩ := h.2 i (Set.mem_univ i) ()
    change x = i at e
    exact iff_of_true (e ▸ hx) (Finset.mem_univ i)
  rw [all]
  decide

/-- A complete table can select an entire profile. -/
def Finds (s : Set α) (f : α → W → Bool) (t : Finset α) : Prop :=
  ∀ T, ((∃ a ∈ s, Matches f T a) ↔ ∃ x ∈ t, Matches f T x)

private theorem recognizes (s : Set α) (f : α → W → Bool) (g : W → Bool) :
    (∃ a ∈ s, Matches f (fun w => some (g w)) a) ↔ g ∈ f '' s := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨a,ha,funext fun w => h w _ rfl⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨a,ha,fun _ _ h => Option.some.inj h⟩

theorem existential_iff (s : Set α) (f : α → W → Bool) (t : Finset α) :
    Finds s f t ↔ f '' s = f '' (t : Set α) := by
  constructor
  · intro all
    ext g
    rw [← recognizes,← recognizes]
    exact all _
  intro eq T
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨x,hx,e⟩ : f a ∈ f '' (t : Set α) := by rw [← eq]; exact ⟨a,ha,rfl⟩
    exact ⟨x,hx,fun w b hb => (congrFun e w).trans (h w b hb)⟩
  rintro ⟨x,hx,h⟩
  obtain ⟨a,ha,e⟩ : f x ∈ f '' s := by rw [eq]; exact ⟨x,hx,rfl⟩
  exact ⟨a,ha,fun w b hb => (congrFun e w).trans (h w b hb)⟩

theorem joint {s : Set α} {f : α → W → Bool} {t : Finset α}
    (sub : ∀ x ∈ t, x ∈ s) (h : Finds s f t) : Captures s f t := by
  refine ⟨sub, ?_⟩
  intro a ha w
  have e := (existential_iff _ _ _).mp h
  obtain ⟨x,hx,eq⟩ : f a ∈ f '' (t : Set α) := by rw [← e]; exact ⟨a,ha,rfl⟩
  exact ⟨x,hx,congrFun eq w⟩

theorem lower {s : Set α} {f : α → W → Bool} {t : Finset α}
    (h : Finds s f t) : (f '' s).ncard ≤ t.card := by
  rw [(existential_iff _ _ _).mp h,← Set.ncard_coe_finset]
  exact Set.ncard_image_le (Finset.finite_toSet _)

theorem optimum [Fintype W] (s : Set α) (f : α → W → Bool) :
    ∃ t : Finset α, (∀ a ∈ t, a ∈ s) ∧ Finds s f t ∧ t.card = (f '' s).ncard := by
  classical
  have rep (i : ↥(f '' s)) : ∃ a ∈ s, f a = i.val := i.property
  choose row valid val using rep
  let t := Finset.univ.image row
  have sub : ∀ a ∈ t, a ∈ s := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact valid i
  have test : Finds s f t := by
    apply (existential_iff _ _ _).mpr
    apply Set.Subset.antisymm _ (Set.image_mono (show (t : Set α) ⊆ s from fun _ h => sub _ h))
    intro g hg
    let i : ↥(f '' s) := ⟨g,hg⟩
    exact ⟨row i,Finset.mem_image_of_mem _ (Finset.mem_univ i),val i⟩
  refine ⟨t,sub,test,le_antisymm ?_ (lower test)⟩
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← Finset.card_univ]
  exact Finset.card_image_le

theorem full_cube [Fintype W] (t : Finset (W → Bool))
    (h : Finds Set.univ id t) : 2 ^ Fintype.card W ≤ t.card := by
  classical
  simpa [Nat.card_eq_fintype_card,Fintype.card_fun] using lower h

assert_kernel_only universal_iff
assert_kernel_only irredundant
assert_kernel_only small
assert_kernel_only no_words
assert_kernel_only antipodes
assert_kernel_only one_hot
assert_kernel_only one_word
assert_kernel_only existential_iff
assert_kernel_only joint
assert_kernel_only lower
assert_kernel_only optimum
assert_kernel_only full_cube
end TetraStereo.Combinatorics.Universal.Guard.Panel
