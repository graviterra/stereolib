import TetraStereo.Replication.PairWords

/-!
# Missing and arbitrarily altered measurements at minimum word length

A known erasure costs one copy of every mandatory direction.
An undetected corruption costs two. No unequal allocation can improve this.
-/
noncomputable section
namespace Replication.PairPanel
open Finset
open scoped Classical

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
variable {g B : ℝ} {n b e s : ℕ} {P : J → I → ℕ}

def Survives (g B : ℝ) (P : J → I → ℕ) (b : ℕ) : Prop :=
  ∀ D : Finset J, D.card ≤ b →
    Identifies g B (fun a : {a : J // a ∉ D} => counts (P a.val))

def Fits (P : J → I → ℕ) (D : Finset J) (s : ℕ) (z : J → ℝ) (x y : I → ℝ) : Prop :=
  ∃ E : Finset J, E.card ≤ s ∧ ∀ a, a ∉ D → a ∉ E → z a = observe (counts (P a)) x y

/-- Erasure locations D are known. Which of the other readings are wrong is unknown. -/
def Corrects (g B : ℝ) (P : J → I → ℕ) (e s : ℕ) : Prop :=
  ∀ D : Finset J, D.card ≤ e → ∀ z x y u v, Separated g B x y → Separated g B u v →
    Fits P D s z x y → Fits P D s z u v → (x = u ∧ y = v) ∨ (x = v ∧ y = u)

omit [Fintype J] in
private lemma split_set {D : Finset J} {a c : ℕ} (h : D.card ≤ a+c) :
    ∃ U V : Finset J, U.card ≤ a ∧ V.card ≤ c ∧ ∀ j ∈ D, j ∈ U ∨ j ∈ V := by
  obtain ⟨U, hu, he⟩ := exists_subset_card_eq (min_le_right a D.card)
  refine ⟨U, D \ U, by omega, ?_, ?_⟩
  · rw [card_sdiff_of_subset hu]
    omega
  · intro j hj
    by_cases hj' : j ∈ U
    · exact Or.inl hj'
    · exact Or.inr (mem_sdiff.mpr ⟨hj, hj'⟩)

omit [DecidableEq I] [Fintype J] in
theorem corruption_iff : Corrects g B P e s ↔ Survives g B P (e+2*s) := by
  constructor
  · intro corr D hd x y u v hx hu same
    obtain ⟨E,T,he,ht,cover⟩ := split_set hd
    rw [two_mul] at ht
    obtain ⟨U,V,hs,hs',split⟩ := split_set ht
    let z (a : J) := if a ∈ U then observe (counts (P a)) u v else observe (counts (P a)) x y
    apply corr E he z x y u v hx hu
    · exact ⟨U, hs, fun a _ ha => if_neg ha⟩
    · refine ⟨V, hs', fun a ha hb => ?_⟩
      by_cases h : a ∈ U
      · exact if_pos h
      have hn : a ∉ D := fun had => h ((split a ((cover a had).resolve_left ha)).resolve_right hb)
      exact (if_neg h).trans (same ⟨a,hn⟩)
  · rintro surv E he z x y u v hx hu ⟨U,hU,hu'⟩ ⟨V,hV,hv'⟩
    have len : (E ∪ U ∪ V).card ≤ e+2*s := by
      have a := card_union_le E U
      have b := card_union_le (E ∪ U) V
      omega
    apply surv (E ∪ U ∪ V) len x y u v hx hu
    rintro ⟨a,ha⟩
    simp only [mem_union, not_or] at ha
    exact (hu' a ha.1.1 ha.1.2).symm.trans (hv' a ha.1.1 ha.2)

def copies (P : J → I → ℕ) (n : ℕ) (ij : I × I) : Finset J :=
  univ.filter (fun a => Hits n ij (P a))

theorem corrects_iff [Nontrivial I] (hg : 0 < g) (hB : g < B)
    (hlo : (n : ℝ) * g < B) (hhi : B ≤ ((n : ℝ)+1) * g)
    (cap : ∀ a, ∑ l, P a l ≤ n+2) :
    Corrects g B P e s ↔ ∀ ij, e+2*s < (copies P n ij).card := by
  rw [corruption_iff]
  constructor
  · intro h ij
    by_contra! le
    obtain ⟨a, ha⟩ := mandatory (P := fun a : {a : J // a ∉ copies P n ij} => P a.val) hg hB hlo (fun a => cap a.val) (h _ le) ij
    exact a.property (mem_filter.mpr ⟨mem_univ _, ha⟩)
  · intro h D hD
    apply complete hg hhi
    intro ij
    obtain ⟨a, ha, he⟩ := exists_mem_notMem_of_card_lt_card (hD.trans_lt (h ij))
    exact ⟨⟨a, he⟩, (mem_filter.mp ha).2⟩

omit [Fintype I] in
private lemma top {p : I → ℕ} {i j : I} (hn : 0 < n) (h : Hits n (i,j) p)
    {l : I} (hl : l ≠ i) : p l < p i := by
  by_cases he : i = j
  · simp only [Hits, if_pos he] at h
    rw [h.2 l hl]
    exact h.1
  · simp only [Hits, if_neg he] at h
    subst p
    simp only [word, if_neg (Ne.symm hl), if_true, if_neg (Ne.symm he)]
    split <;> omega

omit [Fintype I] in
private lemma second {p : I → ℕ} {i j : I} (h : Hits n (i,j) p)
    {l : I} (hl : l ≠ i) : 0 < p l ↔ j = l := by
  by_cases he : i = j
  · subst j
    simp only [Hits, if_true] at h
    simp [h.2 l hl, Ne.symm hl]
  · simp only [Hits, if_neg he] at h
    subst p
    simp [word, Ne.symm hl]
    split <;> simp_all

omit [Fintype I] in
lemma Hits.unique {p : I → ℕ} {a b : I × I} (hn : 0 < n)
    (h : Hits n a p) (k : Hits n b p) : a = b := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨l,m⟩
  have hil : i = l := by
    by_contra hc
    exact (top hn h (Ne.symm hc)).not_ge (top hn k hc).le
  subst l
  have hj : j = m := by
    by_cases he : j = i
    · by_contra neq
      have hmi : m ≠ i := by rw [← he]; exact Ne.symm neq
      exact neq ((second h hmi).mp ((second k hmi).mpr rfl))
    · exact ((second k he).mp ((second h he).mpr rfl)).symm
  rw [hj]

/-- At the shortest length, the exact multiplicity per direction is forced. -/
theorem damage_lower [Nontrivial I] (hg : 0 < g) (hB : g < B)
    (hlo : (n : ℝ) * g < B) (hhi : B ≤ ((n : ℝ)+1) * g)
    (cap : ∀ a, ∑ l, P a l ≤ n+2) (ok : Corrects g B P e s) :
    Fintype.card I ^ 2 * (e+2*s+1) ≤ Fintype.card J := by
  have hn : 0 < n := by
    by_contra! hz
    have h := Nat.eq_zero_of_le_zero hz
    rw [h, Nat.cast_zero, zero_add, one_mul] at hhi
    exact hB.not_ge hhi
  have dis : (↑(univ : Finset (I × I)) : Set (I × I)).PairwiseDisjoint (copies P n) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro t ht hu
    exact hab (Hits.unique hn (mem_filter.mp ht).2 (mem_filter.mp hu).2)
  have lo : ∑ _a : I × I, (e+2*s+1) ≤ ∑ a, (copies P n a).card :=
    sum_le_sum fun a _ => (corrects_iff hg hB hlo hhi cap).mp ok a
  have hi : (univ.biUnion (copies P n)).card ≤ Fintype.card J := card_le_univ _
  rw [card_biUnion dis] at hi
  simpa [sq] using lo.trans hi

def repeated (I : Type*) [DecidableEq I] (n e s : ℕ)
    (a : (I × I) × Fin (e+2*s+1)) : I → ℕ := word (n+1) a.1

/-- Simultaneous attainment of the length and number bounds. -/
theorem damage_upper [Nontrivial I] (hg : 0 < g) (hB : g < B)
    (hlo : (n : ℝ) * g < B) (hhi : B ≤ ((n : ℝ)+1) * g) (e s : ℕ) :
    Corrects g B (repeated I n e s) e s ∧
    (∀ a, ∑ l, repeated I n e s a l = n+2) ∧
    Fintype.card ((I × I) × Fin (e+2*s+1)) = Fintype.card I ^ 2 * (e+2*s+1) := by
  have len (a) : ∑ l, repeated I n e s a l = n+2 := word_cost _ _
  refine ⟨?_, len, by simp [sq]⟩
  apply (corrects_iff hg hB hlo hhi (fun a => (len a).le)).mpr
  rintro ⟨i,j⟩
  let f := fun t : Fin (e+2*s+1) => ((i,j), t)
  have sub : univ.image f ⊆ copies (repeated I n e s) n (i,j) := by
    intro a ha
    obtain ⟨t, _, rfl⟩ := mem_image.mp ha
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_cases he : i = j
    · subst j
      simp only [Hits, repeated, f, if_true]
      exact ⟨by simp [word], fun l hl => by simp [word, Ne.symm hl]⟩
    · simp [Hits, he, repeated, f]
  have lb := card_le_card sub
  rw [card_image_of_injective _ (show Function.Injective f from
    fun _ _ h => congrArg Prod.snd h), card_univ, Fintype.card_fin] at lb
  exact lb

#print axioms corruption_iff
#print axioms corrects_iff
#print axioms damage_lower
#print axioms damage_upper
end Replication.PairPanel
