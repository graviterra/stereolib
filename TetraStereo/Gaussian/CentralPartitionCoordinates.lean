import TetraStereo.Gaussian.CentralPartitionSplit

/-!
# Graviterra — one coordinate of an invariant old relation

For an output i and a finite set of inputs s, the possible outputs
at zero input form an old invariant unary label. A retraction K onto
it is central. With all inputs but one zero, the output modulo this
ambiguity is the value of a central old map of the remaining input.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms ScalarTable
open scoped Classical
variable {V I : Type} [AddCommGroup V] {D : Old V} {P : Set (I → V)}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {K : V →+ V} {i : I} {s : Finset I}

def zeros (P : Set (I → V)) (s : Finset I) := {v ∈ P | ∀ k ∈ s, v k = 0}

def output (P : Set (I → V)) (s : Finset I) (i : I) :=
  {y | ∃ v ∈ zeros P s, v i = y}

def wire (P : Set (I → V)) (s : Finset I) (i j : I) (x y : V) :=
  ∃ v ∈ zeros P (s.erase j), v j = x ∧ v i = y

theorem output_inv (inv : ColumnInvariant.Invariant D P) (s : Finset I) (i : I) :
    Fixed D (output P s i) := by
  rintro T ht y ⟨w,hw,rfl⟩
  exact ⟨T ∘ w,⟨inv _ ht _ hw.1,fun k hk => (congrArg T (hw.2 k hk)).trans T.map_zero⟩,rfl⟩

theorem wire_inv (inv : ColumnInvariant.Invariant D P) (s : Finset I) (i j : I) :
    Stable D (wire P s i j) := by
  rintro T ht x y ⟨w,hw,rfl,rfl⟩
  exact ⟨T ∘ w,⟨inv _ ht _ hw.1,fun k hk => (congrArg T (hw.2 k hk)).trans T.map_zero⟩,rfl,rfl⟩

theorem wire_vertical {j : I} (hj : j ∈ s) :
    Vertical (wire P s i j) = output P s i := by
  ext y
  constructor
  · rintro ⟨w,hw,wj,wi⟩
    refine ⟨w,⟨hw.1,?_⟩,wi⟩
    intro k hk
    by_cases e : k = j
    · rwa [e]
    exact hw.2 k (Finset.mem_erase.mpr ⟨e,hk⟩)
  rintro ⟨w,hw,wi⟩
  exact ⟨w,⟨hw.1,fun k hk => hw.2 _ (Finset.mem_erase.mp hk).2⟩,hw.2 _ hj,wi⟩

variable [Fintype I]

theorem zeros_old (hp : D.has P) (s : Finset I) : D.has (zeros P s) := by
  have h := ColumnInvariant.kernel_old hp (Subtype.val : s → I)
  convert h using 1
  ext v
  change v ∈ P ∧ (∀ k ∈ s, v k = 0) ↔ v ∈ P ∧ select (Subtype.val : s → I) v = 0
  exact and_congr_right fun _ =>
    ⟨fun a => funext fun j => a _ j.property,fun e k hk => congrFun e ⟨k,hk⟩⟩

theorem output_old (hp : D.has P) (s : Finset I) (i : I) : Unary D (output P s i) := by
  have h := ColumnInvariant.select_old (zeros_old hp s) (fun _ : Unit => i)
  unfold Unary
  convert h using 1
  ext v
  exact ⟨fun ⟨x,hx,e⟩ => ⟨x,hx,funext fun _ => e⟩,
    fun ⟨x,hx,e⟩ => ⟨x,hx,congrFun e ()⟩⟩

theorem wire_old (hp : D.has P) (s : Finset I) (i j : I) : Binary D (wire P s i j) := by
  let r : Bool → I := fun b => if b then i else j
  have h := ColumnInvariant.select_old (zeros_old hp (s.erase j)) r
  unfold Binary
  convert h using 1
  ext v
  constructor
  · rintro ⟨x,hx,e,d⟩
    exact ⟨x,hx,funext fun b => by cases b; exact e; exact d⟩
  rintro ⟨x,hx,e⟩
  exact ⟨x,hx,congrFun e false,congrFun e true⟩

theorem component (hd : InAmbient H D) (split : Events D)
    (hp : D.has P) (inv : ColumnInvariant.Invariant D P)
    (k : Retract D (output P s i) K) (central : Central D K) (j : s) :
    ∃ T : V →+ V, Central D T ∧ ∀ x y, wire P s i j.val x y → T x = y-K y := by
  have a := wire_old hp s i j.val
  have b := wire_inv inv s i j.val
  obtain ⟨U,u,c⟩ := split _ a.domain b.domain
  have kv : Retract D (Vertical (wire P s i j.val)) K := by
    rw [wire_vertical j.property]
    exact k
  obtain ⟨T,t⟩ := a.selector hd u kv
  refine ⟨T,t.central b c central,?_⟩
  intro x y h
  refine (t.test _ _).mpr ⟨?_,by rw [map_sub,k.idem,sub_self]⟩
  rw [u.fixes _ ⟨y,h⟩]
  simpa only [sub_zero] using a.diff hd h (show wire P s i j.val 0 (K y) from kv.into y)

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.output_old
#print axioms Graviterra.CentralPartition.wire_vertical
#print axioms Graviterra.CentralPartition.component
