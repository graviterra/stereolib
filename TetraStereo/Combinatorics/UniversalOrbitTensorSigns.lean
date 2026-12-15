import TetraStereo.Combinatorics.UniversalOrbitTensorSignsCut

/-!
# Exact cut exponent for every consistent signed graph

Choosing one sign on each component that meets both sides determines
a nonempty row support bijectively. One-sided components may vary
without changing that support. The formula includes the empty graph
and either empty side of a cut.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph
variable {n : ℕ} {E : Edges n} {L x y : Fin n → Bool}

/-- Read one representative on every component that meets both sides.
Only equality of these codes is used, independent of that choice. -/
noncomputable def cutCode (E : Edges n) (L d : Fin n → Bool) (c : crossed E L) :=
  d c.val.out

theorem cutCode_at (hx : good E x) (hy : good E y)
    (e : cutCode E L x = cutCode E L y) {i : Fin n} (h : component E i ∈ crossed E L) :
    x i = y i :=
  (hx.agree hy (i := (component E i).out) (j := i) (Quotient.out_eq _)).mp
    (congrFun e ⟨_,h⟩)

theorem apart_iff_cutCode (hx : good E x) (hy : good E y) :
    apart E L x y ↔ cutCode E L x = cutCode E L y := by
  constructor
  · intro join
    have z : good E (splice L x y) := join
    funext c
    obtain ⟨⟨i,hi,left⟩,⟨j,hj,right⟩⟩ := c.property
    have h := (z.agree hy (hi.trans hj.symm)).mpr (by simp [splice,right])
    exact (hx.agree hy (i := i) (j := c.val.out) (hi.trans (Quotient.out_eq _).symm)).mp
      (by simpa [splice,left] using h)
  intro e i j
  by_cases a : active E i j
  · have key := component_eq.mpr (Relation.EqvGen.rel i j a)
    cases hi : L i <;> cases hj : L j <;> simp only [splice,hi,hj,Bool.false_eq_true,
      if_false,if_true]
    · exact hy i j
    · rw [cutCode_at hx hy e (i := j) ⟨⟨j,rfl,hj⟩,⟨i,key,hi⟩⟩]
      exact hy i j
    · rw [cutCode_at hx hy e (i := i) ⟨⟨i,rfl,hi⟩,⟨j,key.symm,hj⟩⟩]
      exact hy i j
    exact hx i j
  exact ⟨fun p => (a (.inl p)).elim,fun p => (a (.inr p)).elim⟩

theorem cutCode_all (L : Fin n → Bool) (hx : good E x) (f : crossed E L → Bool) :
    ∃ d, good E d ∧ cutCode E L d = f := by
  classical
  let keep := fun c : Component E =>
    if h : c ∈ crossed E L then decide (x c.out = f ⟨c,h⟩) else true
  refine ⟨_,hx.flip keep,?_⟩
  funext c
  have key : component E c.val.out = c.val := Quotient.out_eq _
  simp only [cutCode,key,keep,dif_pos c.property,decide_eq_true_eq]
  cases x c.val.out <;> cases f c <;> decide

theorem row_eq_of_shared {x' : Fin n → Bool} (h : apart E L x y) (k : apart E L x' y) :
    {z | apart E L x z} = {z | apart E L x' z} := by
  ext z
  exact ⟨apart_rect E L x' x y z k h,apart_rect E L x x' y z h k⟩

theorem row_eq_iff_cutCode (hx : good E x) (hy : good E y) :
    {z | apart E L x z} = {z | apart E L y z} ↔ cutCode E L x = cutCode E L y := by
  rw [← apart_iff_cutCode hx hy]
  have h := (apart_self E L y).mpr hy
  refine ⟨fun e => ?_,fun k => row_eq_of_shared k h⟩
  exact (Set.ext_iff.mp e y).mpr h

theorem supported_iff (s : Set (Fin n → Bool)) : s ∈ rowSupport E L ↔
    ∃ d, good E d ∧ s = {y | apart E L d y} := by
  constructor
  · rintro ⟨⟨v,hv⟩,u,rfl⟩
    have g : good E (splice L u v) := hv
    have h : apart E L (splice L u v) v := by
      have e : splice L (splice L u v) v = splice L u v := by
        funext i
        cases t : L i <;> simp [splice,t]
      rwa [apart,e]
    exact ⟨_,g,row_eq_of_shared hv h⟩
  rintro ⟨d,g,rfl⟩
  exact ⟨⟨d,(apart_self E L d).mpr g⟩,d,rfl⟩

theorem rowSupport_equiv (E : Edges n) (L : Fin n → Bool) (h : ∃ d, good E d) :
    Nonempty ((↥(crossed E L) → Bool) ≃ ↥(rowSupport E L)) := by
  obtain ⟨base,hbase⟩ := h
  choose d ok code using cutCode_all L hbase
  let F : (↥(crossed E L) → Bool) → ↥(rowSupport E L) :=
    fun f => ⟨_,(supported_iff _).mpr ⟨d f,ok f,rfl⟩⟩
  have bij : Function.Bijective F := by
    constructor
    · intro f g e
      have k := (row_eq_iff_cutCode (L := L) (ok f) (ok g)).mp (congrArg Subtype.val e)
      rwa [code,code] at k
    rintro ⟨s,hs⟩
    obtain ⟨u,hu,rfl⟩ := (supported_iff _).mp hs
    exact ⟨cutCode E L u,Subtype.ext ((row_eq_iff_cutCode (ok _) hu).mpr (code _))⟩
  exact ⟨Equiv.ofBijective F bij⟩

theorem rowSupport_count (E : Edges n) (L : Fin n → Bool) (h : ∃ d, good E d) :
    Nat.card ↥(rowSupport E L) = 2 ^ Nat.card ↥(crossed E L) := by
  obtain ⟨e⟩ := rowSupport_equiv E L h
  rw [← Nat.card_congr e,Nat.card_fun,show Nat.card Bool = 2 by simp]

assert_kernel_only cutCode_at
assert_kernel_only apart_iff_cutCode
assert_kernel_only cutCode_all
assert_kernel_only row_eq_of_shared
assert_kernel_only row_eq_iff_cutCode
assert_kernel_only supported_iff
assert_kernel_only rowSupport_equiv
assert_kernel_only rowSupport_count
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph
