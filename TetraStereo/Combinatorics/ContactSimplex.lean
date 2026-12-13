import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import TetraStereo.Combinatorics.ContactHull

/-! # A sharp arity obstruction for binary simplex reports

Choose a minimum set of varying blocks that distinguishes the reports by
their changes under isolated flips. Every chosen block has a report private
to it on the chosen set, by XOR closure. Combining these reports forces a
single report to use every chosen block. Distinguishability supplies the
cardinality bound. Offsets disappear when comparing with a reference state.
-/

namespace TetraStereo.Combinatorics.ContactSimplex

open ContactMajority ContactHull
open scoped Classical

variable {I J : Type*}

/-- A minimum separating set of columns of a binary table whose rows are
closed under XOR admits a unit row at every chosen column. -/
private theorem private_rows [Fintype I] (d : J → I → Bool) (good : I → Prop)
    (sep : ∀ a b, (∀ i, good i → d a i = d b i) → a = b)
    (add : ∀ a b, ∃ c, ∀ i, good i → d c i = (d a i ^^ d b i)) :
    ∃ U : Finset I, (∀ i ∈ U, good i) ∧
      (∀ a b, (∀ i ∈ U, d a i = d b i) → a = b) ∧
      ∀ i ∈ U, ∃ j, d j i = true ∧ ∀ k ∈ U, k ≠ i → d j k = false := by
  let valid (U : Finset I) := (∀ i ∈ U, good i) ∧
      (∀ a b, (∀ i ∈ U, d a i = d b i) → a = b)
  have ex : ∃ n, ∃ U : Finset I, valid U ∧ U.card = n := by
    refine ⟨_, Finset.univ.filter good, ⟨?_, ?_⟩, rfl⟩
    · exact fun _ hi => (Finset.mem_filter.mp hi).2
    · exact fun a b h => sep a b (fun i hi => h i (by simp [hi]))
  obtain ⟨U, hU, size⟩ := Nat.find_spec ex
  refine ⟨U, hU.1, hU.2, ?_⟩
  intro i hi
  have lost : ¬valid (U.erase i) := by
    intro h
    have le := Nat.find_min' ex ⟨U.erase i, h, rfl⟩
    rw [← size] at le
    exact (Finset.card_erase_lt_of_mem hi).not_ge le
  have witness : ∃ a b, (∀ k ∈ U.erase i, d a k = d b k) ∧ d a i ≠ d b i := by
    by_contra no
    apply lost
    refine ⟨fun k hk => hU.1 k (Finset.mem_of_mem_erase hk), ?_⟩
    intro a b same
    apply hU.2 a b
    intro k hk
    by_cases e : k = i
    · subst k
      exact by_contra fun diff => no ⟨a, b, same, diff⟩
    · exact same k (Finset.mem_erase.mpr ⟨e, hk⟩)
  obtain ⟨a, b, same, diff⟩ := witness
  obtain ⟨c, hc⟩ := add a b
  refine ⟨c, ?_, ?_⟩
  · rw [hc i (hU.1 i hi)]
    exact (show ∀ x y : Bool, x ≠ y → (x ^^ y) = true by decide) _ _ diff
  · intro k hk ne
    rw [hc k (hU.1 k hk), same k (Finset.mem_erase.mpr ⟨ne, hk⟩)]
    simp

private theorem all_ones [Nonempty J] (d : J → I → Bool) (U : Finset I)
    (unit : ∀ i ∈ U, ∃ j, d j i = true ∧ ∀ k ∈ U, k ≠ i → d j k = false)
    (add : ∀ a b, ∃ c, ∀ i ∈ U, d c i = (d a i ^^ d b i)) :
    ∃ j, ∀ i ∈ U, d j i = true := by
  suffices ∀ V : Finset I, V ⊆ U → ∃ j, ∀ i ∈ V, d j i = true from this U (by simp)
  intro V
  induction V using Finset.induction_on with
  | empty =>
    obtain ⟨j⟩ := ‹Nonempty J›
    exact fun _ => ⟨j, by simp⟩
  | @insert i V fresh ih =>
    intro sub
    obtain ⟨hi, hv⟩ := Finset.insert_subset_iff.mp sub
    obtain ⟨a, ha⟩ := ih hv
    by_cases yes : d a i = true
    · exact ⟨a, by simpa only [Finset.forall_mem_insert] using And.intro yes ha⟩
    obtain ⟨b, hb, others⟩ := unit i hi
    obtain ⟨c, hc⟩ := add a b
    refine ⟨c, ?_⟩
    rw [Finset.forall_mem_insert]
    constructor
    · simp [hc i hi, hb, yes]
    · intro k hk
      have ne : k ≠ i := fun e => fresh (e ▸ hk)
      simp [hc k (hv hk), ha k hk, others k (hv hk) ne]

def change (m : List I) (x z : I → Bool) : Bool := parity m z ^^ parity m x

private theorem change_affine (m : List I) (x : I → Bool) : Affine (change m x) := by
  intro a b c
  unfold change
  rw [parity_affine m a b c]
  exact (show ∀ a b c d : Bool, (((a ^^ b) ^^ c) ^^ d) =
    (((a ^^ d) ^^ (b ^^ d)) ^^ (c ^^ d)) by decide) _ _ _ _

private theorem add_on_flip [Fintype I] {R : Set (I → Bool)} (closed : Closed R)
    {x : I → Bool} (hx : x ∈ R) (a b c : List I)
    (sum : ∀ z ∈ R, change c x z = (change a x z ^^ change b x z))
    (i : I) (hi : Varies R i) :
    change c x (flip R i x) = (change a x (flip R i x) ^^ change b x (flip R i x)) := by
  let f := fun z => (change c x z ^^ (change a x z ^^ change b x z))
  have aff : Affine f := by
    intro u v w
    dsimp [f]
    rw [change_affine c x u v w, change_affine a x u v w, change_affine b x u v w]
    simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]
  have zero : ∀ z ∈ R, f z = false := by
    intro z hz
    simp [f, sum z hz]
  have h := (affine_iff_free closed hx aff false).mp zero _ (Free.step Free.base hi)
  exact (show ∀ p q : Bool, (p ^^ q) = false → p = q by decide) _ _ h

private theorem change_hits {R : Set (I → Bool)} (x : I → Bool) (i : I) (s : List I)
    (h : change s x (flip R i x) = true) : ∃ k ∈ s, SameBlock R i k := by
  by_contra miss
  have eq : parity s (flip R i x) = parity s x := by
    suffices ∀ t : List I, (∀ k ∈ t, ¬SameBlock R i k) →
        parity t (flip R i x) = parity t x from this s (fun k hk sk => miss ⟨k, hk, sk⟩)
    intro t
    induction t with
    | nil => exact fun _ => rfl
    | cons k t ih =>
      intro h
      obtain ⟨ne, rest⟩ := List.forall_mem_cons.mp h
      rw [parity, parity, show flip R i x k = x k from if_neg ne, ih rest]
  simp [change, eq] at h

/-- Each chosen block needs its own occurrence in a row of all ones. -/
private theorem length_bound {R : Set (I → Bool)} (x : I → Bool) (m : J → List I)
    (U : Finset I) (j : J) (ones : ∀ i ∈ U, change (m j) x (flip R i x) = true)
    (unit : ∀ i ∈ U, ∃ a, change (m a) x (flip R i x) = true ∧
      ∀ k ∈ U, k ≠ i → change (m a) x (flip R k x) = false) : U.card ≤ (m j).length := by
  have hit (i : U) := change_hits x i.val (m j) (ones i.val i.property)
  let pick : U → (m j).toFinset := fun i =>
    ⟨Classical.choose (hit i), List.mem_toFinset.mpr (Classical.choose_spec (hit i)).1⟩
  have inj : Function.Injective pick := by
    intro i k eq
    have same (a : U) : SameBlock R a.val (pick a).val := (Classical.choose_spec (hit a)).2
    have first := same i
    rw [eq] at first
    have ik := (sameBlock_equivalence R).trans first ((sameBlock_equivalence R).symm (same k))
    have flips : flip R i.val x = flip R k.val x := by
      funext t
      have iff : SameBlock R i.val t ↔ SameBlock R k.val t :=
        ⟨fun h => (sameBlock_equivalence R).trans ((sameBlock_equivalence R).symm ik) h,
         fun h => (sameBlock_equivalence R).trans ik h⟩
      simp only [ContactHull.flip, iff]
    apply Subtype.ext
    by_contra ne
    obtain ⟨a, ha, other⟩ := unit i.val i.property
    rw [flips, other k.val k.property (Ne.symm ne)] at ha
    contradiction
  have le := Fintype.card_le_of_injective pick inj
  rw [Fintype.card_coe, Fintype.card_coe] at le
  exact le.trans (List.toFinset_card_le _)

/-- A family of distinct reports modulo constants, closed under XOR modulo
constants, needs a list at least as long as its binary logarithmic size. -/
theorem arity_lower_bound [Fintype I] [Fintype J] [Nonempty J] {R : Set (I → Bool)}
    (closed : Closed R) {x : I → Bool} (hx : x ∈ R) (m : J → List I) (r : ℕ)
    (size : 2 ^ r ≤ Fintype.card J)
    (distinct : ∀ a b, (∀ z ∈ R, change (m a) x z = change (m b) x z) → a = b)
    (add : ∀ a b, ∃ c, ∀ z ∈ R,
      change (m c) x z = (change (m a) x z ^^ change (m b) x z)) :
    ∃ j, r ≤ (m j).length := by
  let d := fun j i => change (m j) x (flip R i x)
  have plus (a b : J) : ∃ c, ∀ i, Varies R i → d c i = (d a i ^^ d b i) := by
    obtain ⟨c, hc⟩ := add a b
    exact ⟨c, add_on_flip closed hx _ _ _ hc⟩
  have separates (a b : J) (same : ∀ i, Varies R i → d a i = d b i) : a = b := by
    obtain ⟨c, hc⟩ := add a b
    have stable : ∀ z ∈ R, parity (m c) z = parity (m c) x := by
      apply (parity_iff_even closed hx _ _).mpr
      refine ⟨rfl, fun i hi => (parity_flip R i _ x).mp ?_⟩
      have zero : d c i = false := by
        change change (m c) x (flip R i x) = false
        rw [add_on_flip closed hx _ _ _ hc i hi]
        change (d a i ^^ d b i) = false
        rw [same i hi]
        simp
      exact (show ∀ p q : Bool, (p ^^ q) = false → p = q by decide) _ _ zero
    apply distinct a b
    intro z hz
    have eq := hc z hz
    rw [show change (m c) x z = false by simp [change, stable z hz]] at eq
    exact (show ∀ p q : Bool, (p ^^ q) = false → p = q by decide) _ _ eq.symm
  obtain ⟨U, good, sep, unit⟩ := private_rows d (Varies R) separates plus
  obtain ⟨j, ones⟩ := all_ones d U unit (by
    intro a b
    obtain ⟨c, hc⟩ := plus a b
    exact ⟨c, fun i hi => hc i (good i hi)⟩)
  let encode := fun j (i : U) => d j i.val
  have inj : Function.Injective encode :=
    fun a b he => sep a b (fun i hi => congrFun he ⟨i, hi⟩)
  have le := size.trans (Fintype.card_le_of_injective encode inj)
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at le
  exact ⟨j, ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le).trans
    (length_bound (R := R) x m U j ones unit)⟩

/-- Evaluation of a binary linear form, indexed by its coefficient vector. -/
def dot : {r : ℕ} → (Fin r → Bool) → (Fin r → Bool) → Bool
  | 0, _, _ => false
  | _ + 1, a, t => (a 0 && t 0) ^^ dot (fun i => a i.succ) (fun i => t i.succ)

variable {r : ℕ}

private theorem dot_left_zero (t : Fin r → Bool) : dot (fun _ => false) t = false := by
  induction r with
  | zero => rfl
  | succ r ih => simp [dot, ih]

private theorem dot_right_zero (a : Fin r → Bool) : dot a (fun _ => false) = false := by
  induction r with
  | zero => rfl
  | succ r ih => simp [dot, ih]

theorem dot_add (a b t : Fin r → Bool) :
    dot (fun i => a i ^^ b i) t = (dot a t ^^ dot b t) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [dot]
    rw [ih (fun i => a i.succ) (fun i => b i.succ)]
    exact (show ∀ x y z p q : Bool, (((x ^^ y) && z) ^^ (p ^^ q)) =
      (((x && z) ^^ p) ^^ ((y && z) ^^ q)) by decide) _ _ _ _ _

theorem dot_separates (a b : Fin r → Bool) (eq : ∀ t, dot a t = dot b t) : a = b := by
  induction r with
  | zero => exact funext fun i => Fin.elim0 i
  | succ r ih =>
    have head : a 0 = b 0 := by
      simpa [dot, dot_right_zero] using eq (Fin.cons true (fun _ => false))
    have tail : (fun i : Fin r => a i.succ) = (fun i => b i.succ) := by
      apply ih
      intro t
      simpa [dot] using eq (Fin.cons false t)
    funext i
    exact Fin.cases head (fun j => congrFun tail j) i

abbrev NonzeroForm (r : ℕ) := {a : Fin r → Bool // a ≠ fun _ => false}

/-- If the observed words are exactly the binary simplex code, one of
the nonzero forms requires at least r occurrences of hidden inputs.
The forward and reverse image conditions do not assume a unique lift. -/
theorem simplex_lower_bound [Fintype I] {R : Set (I → Bool)} (closed : Closed R)
    (positive : 0 < r) (m : NonzeroForm r → List I) (offset : NonzeroForm r → Bool)
    (sound : ∀ z ∈ R, ∃ t : Fin r → Bool, ∀ a : NonzeroForm r,
      (offset a ^^ parity (m a) z) = dot a.val t)
    (onto : ∀ t : Fin r → Bool, ∃ z ∈ R, ∀ a : NonzeroForm r,
      (offset a ^^ parity (m a) z) = dot a.val t) :
    ∃ a : NonzeroForm r, r ≤ (m a).length := by
  obtain ⟨x, hx, zero⟩ := onto (fun _ => false)
  let full := fun a : Fin r → Bool =>
    if h : a ≠ (fun _ => false) then m ⟨a, h⟩ else []
  have convert (z : I → Bool) (t : Fin r → Bool)
      (hz : ∀ a : NonzeroForm r, (offset a ^^ parity (m a) z) = dot a.val t)
      (a : Fin r → Bool) : change (full a) x z = dot a t := by
    by_cases ne : a ≠ (fun _ => false)
    · let p : NonzeroForm r := ⟨a, ne⟩
      have eq : (offset p ^^ parity (m p) x) = false := (zero p).trans (dot_right_zero _)
      have f : full a = m p := dif_pos ne
      rw [f]
      change (parity (m p) z ^^ parity (m p) x) = dot p.val t
      rw [← hz p]
      exact (show ∀ a b c : Bool, (a ^^ b) = false → (c ^^ b) = (a ^^ c)
        by decide) _ _ _ eq
    · have e : a = (fun _ => false) := not_not.mp ne
      rw [show full a = [] from dif_neg ne, e, dot_left_zero]
      rfl
  have distinct (a b : Fin r → Bool)
      (h : ∀ z ∈ R, change (full a) x z = change (full b) x z) : a = b := by
    apply dot_separates
    intro t
    obtain ⟨z, hz, words⟩ := onto t
    rw [← convert z t words a, ← convert z t words b, h z hz]
  have add (a b : Fin r → Bool) : ∃ c, ∀ z ∈ R,
      change (full c) x z = (change (full a) x z ^^ change (full b) x z) := by
    refine ⟨fun i => a i ^^ b i, ?_⟩
    intro z hz
    obtain ⟨t, words⟩ := sound z hz
    simp only [convert z t words, dot_add]
  have size : 2 ^ r ≤ Fintype.card (Fin r → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨a, ha⟩ := arity_lower_bound closed hx full r size distinct add
  by_cases ne : a ≠ (fun _ => false)
  · rw [show full a = m ⟨a, ne⟩ from dif_pos ne] at ha
    exact ⟨⟨a, ne⟩, ha⟩
  · rw [show full a = [] from dif_neg ne, List.length_nil] at ha
    exact (positive.not_ge ha).elim

assert_kernel_only TetraStereo.Combinatorics.ContactSimplex.arity_lower_bound
assert_kernel_only TetraStereo.Combinatorics.ContactSimplex.dot_add
assert_kernel_only TetraStereo.Combinatorics.ContactSimplex.dot_separates
assert_kernel_only TetraStereo.Combinatorics.ContactSimplex.simplex_lower_bound

end TetraStereo.Combinatorics.ContactSimplex
