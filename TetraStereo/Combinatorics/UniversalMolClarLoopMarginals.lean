import TetraStereo.Combinatorics.UniversalMolClarLoopWitness
import TetraStereo.Combinatorics.UniversalMolClarPartialTrace

/-! # Partial traces on arbitrary individual sites

Labels x and y matter only on the retained set. The off-set bits
of the two summation labels must agree. The Gram convention places
the conjugated amplitude first. Pauli words on any subset of the
retained sites characterize this entire matrix, including entries
with extra identity factors.
-/
namespace TetraStereo.Clar.Quantum
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J] {r s : ℕ}

def keptLabels (S : Finset J) (x y a b : Spin J) :=
  ∀ j, if j ∈ S then a j = x j ∧ b j = y j else a j = b j

def partialTrace (A : Ens (Spin J) r) (S : Finset J) (x y : Spin J) :=
  ∑ a, ∑ b, if keptLabels S x y a b then gram A a b else 0

def support (w : Word J) := univ.filter fun j => w j ≠ one

theorem cut_entry (S : Finset J) (x y a b : Spin J) :
    cut S x y a b = if keptLabels S x y a b then 1 else 0 := by
  have e (j : J) : (if j ∈ S then single (x j) (y j) else eye) (a j) (b j) =
      if (if j ∈ S then a j = x j ∧ b j = y j else a j = b j) then 1 else 0 := by
    by_cases h : j ∈ S <;> simp [h,single,eye]
  simp only [cut,tens,e]
  by_cases h : keptLabels S x y a b
  · rw [if_pos h]
    exact prod_eq_one fun j _ => if_pos (h j)
  · rw [if_neg h]
    obtain ⟨j,n⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ j) (if_neg n)

theorem partial_read (A : Ens (Spin J) r) (S : Finset J) (x y : Spin J) :
    partialTrace A S x y = read A (cut S x y) := by
  simp only [partialTrace,read,pair,cut_entry,mul_ite,mul_one,mul_zero]

theorem span_cut {w : Word J} {S : Finset J} (h : support w ⊆ S) :
    Span (fun M => ∃ x y, M = cut S x y) (matrix w) := by
  let P := fun i O => ∃ a b : Bool, O = if i ∈ S then single a b else eye
  have each (i) : Span (P i) (pauli (w i)) := by
    by_cases t : i ∈ S
    · exact (single_span _).mono fun _ ⟨a,b,e⟩ => ⟨a,b,by rw [if_pos t,e]⟩
    · have e : w i = one := by_contra fun n => t (h (mem_filter.mpr ⟨mem_univ _,n⟩))
      exact .atom ⟨false,false,by rw [if_neg t,e,pauli_one]⟩
  apply (tens_span (pauli ∘ w) (P := P) each).mono
  rintro _ ⟨v,hv,rfl⟩
  unfold P at hv
  choose x y e using hv
  exact ⟨x,y,congrArg tens (funext e)⟩

theorem partial_iff {A : Ens (Spin J) r} {B : Ens (Spin J) s} {S : Finset J} :
    partialTrace A S = partialTrace B S ↔
      ∀ w, support w ⊆ S → read A (matrix w) = read B (matrix w) := by
  constructor
  · intro e w h
    apply Span.equal (span_cut h)
    rintro _ ⟨x,y,rfl⟩
    exact (partial_read A S x y).symm.trans
      ((congrFun (congrFun e x) y).trans (partial_read B S x y))
  · intro e
    funext x y
    rw [partial_read,partial_read]
    apply Span.equal (cut_span S x y)
    rintro _ ⟨w,h,rfl⟩
    exact e w fun j hj => by_contra fun n => (mem_filter.mp hj).2 (h j n)

def UpTo (t : ℕ) (A : Ens (Spin J) r) (B : Ens (Spin J) s) :=
  ∀ S : Finset J, S.card ≤ t → partialTrace A S = partialTrace B S

theorem up_to_iff {t : ℕ} {A : Ens (Spin J) r} {B : Ens (Spin J) s} :
    UpTo t A B ↔ ∀ w, weight w ≤ t → read A (matrix w) = read B (matrix w) := by
  constructor
  · exact fun h w hw => partial_iff.mp (h (support w) hw) w Subset.rfl
  · exact fun h _ e => partial_iff.mpr fun w s => h w ((card_le_card s).trans e)

theorem two_singlets {A : Ens (Spin J) r} {B : Ens (Spin J) s}
    (ha : Invariant A) (hb : Invariant B) (z : SameZ A B) :
    UpTo 2 A B := by
  exact up_to_iff.mpr fun _ hw => even_readings ha hb z (hw.trans (by decide)) (.inl hw)

assert_kernel_only partial_read
assert_kernel_only partial_iff
assert_kernel_only up_to_iff
assert_kernel_only two_singlets
end
end TetraStereo.Clar.Quantum
