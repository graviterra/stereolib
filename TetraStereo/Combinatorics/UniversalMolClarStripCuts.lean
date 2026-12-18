import TetraStereo.Combinatorics.UniversalMolClarStripSegment

/-! # Restricting a collection of matchings to closed site sets

Any edge where the active matchings disagree contributes a
nonconstant local difference on its cut. Conversely each local
difference is a circulation of value zero. The unused complement
of a maximum collection of varying cuts contains only fixed bonds.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {P Q : Perm I} {A : Finset (Perm I)}
  {T : Finset (Sites I)} {n : ℕ} {U : Fin n → Finset (Sites I)}

/-- The active union uses this edge in at least one matching. -/
def Used (A : Finset (Perm I)) (e : Edge E) := ∃ Q ∈ A, Q (R e) = L e

/-- This right site has at least two partners, one supplied by P. -/
def Mobile (A : Finset (Perm I)) (P : Perm I) (r : I) := ∃ Q ∈ A, Q r ≠ P r

/-- A closed site set on which the active matchings vary. -/
structure Pool (E : I → I → Prop) (A : Finset (Perm I)) (P : Perm I)
    (T : Finset (Sites I)) : Prop where
  base : P ∈ A
  allowed : ∀ Q ∈ A, Allowed E Q
  closed : ∀ Q ∈ A, internal Q T
  rich : ∃ Q ∈ A, ∃ r, Sum.inr r ∈ T ∧ Q r ≠ P r

/-- The input cuts may each still contain fixed dimers. -/
structure Cuts (E : I → I → Prop) (A : Finset (Perm I)) (P : Perm I)
    (U : Fin n → Finset (Sites I)) : Prop where
  base : P ∈ A
  allowed : ∀ Q ∈ A, Allowed E Q
  sep : ∀ i j, i ≠ j → Disjoint (U i) (U j)
  closed : ∀ Q ∈ A, ∀ i, internal Q (U i)
  rich : ∀ i, ∃ Q ∈ A, ∃ r, Sum.inr r ∈ U i ∧ Q r ≠ P r

theorem Cuts.one (c : Cuts E A P U) (i) : Pool E A P (U i) :=
  ⟨c.base,c.allowed,fun Q h => c.closed Q h i,c.rich i⟩

def localDrop (T : Finset (Sites I)) (P Q : Perm I) (e : Edge E) : ℤ :=
  if Sum.inr (R e) ∈ T then price P e - price Q e else 0

theorem from_variation {e : Edge E}
    (h : ∃ Q ∈ A, ∃ W ∈ A, localDrop T P Q e ≠ localDrop T P W e) :
    Sum.inr (R e) ∈ T ∧ Used A e := by
  obtain ⟨Q,hq,W,hw,n⟩ := h
  by_cases x : Sum.inr (R e) ∈ T
  · refine ⟨x,?_⟩
    by_contra k
    have a : Q (R e) ≠ L e := fun f => k ⟨Q,hq,f⟩
    have b : W (R e) ≠ L e := fun f => k ⟨W,hw,f⟩
    exact n (by simp [localDrop,price,a,b])
  exact False.elim (n (by simp [localDrop,x]))

theorem to_variation (base : P ∈ A) {e : Edge E} (m : Sum.inr (R e) ∈ T)
    (live : Mobile A P (R e)) (used : Used A e) :
    ∃ Q ∈ A, ∃ W ∈ A, localDrop T P Q e ≠ localDrop T P W e := by
  obtain ⟨Q,hq,v⟩ := live
  obtain ⟨W,hw,w⟩ := used
  by_cases h : P (R e) = L e
  · have k : Q (R e) ≠ L e := h ▸ v
    exact ⟨P,base,Q,hq,by simp [localDrop,price,m,h,k]⟩
  exact ⟨P,base,W,hw,by simp [localDrop,price,m,h,w]⟩

variable [Fintype I] {a : Chart E} {B : Finset Point}

theorem Cuts.cover (c : Cuts E A P U) (G : Solid a B) (cl : ClarNumber E n) {r}
    (m : Mobile A P r) : ∃ i, Sum.inr r ∈ U i := by
  obtain ⟨Q,hq,y⟩ := m
  by_contra! miss
  let V := univ.filter (fun v => ∀ i, v ∉ U i)
  have off (i) : Disjoint V (U i) := disjoint_left.mpr fun v hv => (mem_filter.mp hv).2 i
  have closed (D) (d : D ∈ A) : internal D V := by
    intro s
    simp only [V,mem_filter,mem_univ,true_and]
    exact forall_congr' fun i => not_congr (c.closed D d i s)
  have ok (i) : Can E P (U i) := by
    obtain ⟨D,d,v,h,t⟩ := c.rich i
    exact ⟨c.closed P c.base i,D,c.allowed _ d,c.closed D d i,v,h,t⟩
  have clash := more (c.allowed _ c.base) U c.sep ok V off
    ⟨closed P c.base,Q,c.allowed _ hq,closed Q hq,r,mem_filter.mpr ⟨mem_univ _,miss⟩,y⟩
  obtain ⟨k,h,upper,_⟩ := minimax G (c.allowed _ c.base)
  have := (upper _ clash).trans (cl.2 k h.1)
  omega

theorem local_regular (p : Allowed E P) (q : Allowed E Q) (hp : internal P T)
    (hq : internal Q T) : Regular (localDrop (E := E) T P Q) 0 := by
  let v (e : Edge E) := price P e - price Q e
  have zero : Regular v 0 := (priced p).sub (priced q)
  have at_left (e : Edge E) :
      localDrop T P Q e = if Sum.inl (L e) ∈ T then v e else 0 := by
    by_cases h : P (R e) = L e
    · simp only [localDrop,← h,hp (R e),v]
    by_cases g : Q (R e) = L e
    · simp only [localDrop,← g,hq (R e),v]
    simp [localDrop,v,price,h,g]
  constructor
  · intro r
    rw [← show (if Sum.inr r ∈ T then line R v r else 0) = 0 by simp [zero.1]]
    unfold line
    rw [ite_sum_zero]
    exact sum_congr rfl fun e _ => by
      by_cases h : R e = r <;> simp [localDrop,h,v]
  intro l
  rw [← show (if Sum.inl l ∈ T then line L v l else 0) = 0 by simp [zero.2]]
  unfold line
  rw [ite_sum_zero]
  exact sum_congr rfl fun e _ => by
    by_cases h : L e = l <;> simp [at_left,h]

assert_kernel_only Cuts.cover
assert_kernel_only local_regular
end
end TetraStereo.Clar.Hex.Strip
