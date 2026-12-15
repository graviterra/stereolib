import TetraStereo.Combinatorics.UniversalPackingProgram

/-!
# Checking a supplied reconstruction order before use

The supplied order is last site first. The reference enumeration may repeat
sites but must cover the whole vertex type for global soundness. The check
concerns only the graph. Regularity at a particular drawing is separate.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip HexagonCage.Runtime
variable {I : Type}

private theorem bounded_step (ℓ : I → I → ℚ) (i : I) (ns : List I) (le : ns.length ≤ 3) :
    (∀ t ∈ makeStep ℓ i ns, t.site = i ∧ t.pins.uses = ns) ∧
    (∀ q : I → V, (∀ t ∈ makeStep ℓ i ns, t.pins.Fits q (q t.site)) ↔
      ∀ a ∈ ns, ‖q i-q a‖^2 = (ℓ i a : ℝ)) := by
  rcases ns with _|⟨a,ns⟩
  · simp [makeStep]
  rcases ns with _|⟨b,ns⟩
  · simp [makeStep,Pins.uses,Pins.Fits]
  rcases ns with _|⟨c,ns⟩
  · simp [makeStep,Pins.uses,Pins.Fits]
  rcases ns with _|⟨d,ns⟩
  · simp [makeStep,Pins.uses,Pins.Fits]
  simp only [List.length_cons] at le
  omega

namespace Net
variable (G : Net I) [DecidableRel G.edge]

def WidthThree : List I → Prop
  | [] => True
  | i::xs => (G.earlier i xs).length ≤ 3 ∧ WidthThree xs

theorem width_of_independent {xs : List I} {p : I → V}
    (nd : xs.Nodup) (ok : G.Independent p xs) : G.WidthThree xs := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    have tail := (List.nodup_cons.mp nd).2
    rw [Independent] at ok
    refine ⟨?_,ih tail ok.2⟩
    let ns := G.earlier i xs
    have hn : ns.Nodup := tail.filter _
    let f : Fin ns.length → {j // j ∈ ns} := fun k => ⟨ns.get k,ns.get_mem k⟩
    have inj : Function.Injective f := fun _ _ h => hn.get_inj_iff.mp (congrArg Subtype.val h)
    simpa [V,finrank_euclideanSpace] using (ok.1.comp f inj).fintype_card_le_finrank

private theorem width_sound {xs : List I} (nd : xs.Nodup) (ok : G.WidthThree xs) :
    Ordered (G.rows xs) ∧ (∀ t ∈ G.rows xs, t.site ∈ xs ∧ t.pins.uses ⊆ xs) ∧
      ∀ q, Satisfies (G.rows xs) q ↔ G.On xs q := by
  induction xs with
  | nil => simp [rows,Ordered,Satisfies,On]
  | cons i xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rw [WidthThree] at ok
    obtain ⟨ord,inside,eq⟩ := ih nd ok.2
    have sub : G.earlier i xs ⊆ xs := fun _ h => (G.mem_earlier.mp h).1
    obtain ⟨a,b⟩ := bounded_step G.sq i (G.earlier i xs) ok.1
    refine ⟨?_,?_,?_⟩
    · rw [rows]
      cases e : makeStep G.sq i (G.earlier i xs) with
      | none => exact ord
      | some r =>
        obtain ⟨u,v⟩ := a r e
        change Ordered (r::G.rows xs)
        rw [Ordered,u,v]
        refine ⟨fun g => fresh (sub g),?_,ord⟩
        intro t ht
        have g := inside t ht
        exact ⟨fun e => fresh (e ▸ g.1),fun k => fresh (g.2 k)⟩
    · intro r hr
      rw [rows,List.mem_append,Option.mem_toList] at hr
      rcases hr with h|h
      · rw [(a r h).1,(a r h).2]
        exact ⟨List.mem_cons_self,fun _ h' => List.mem_cons_of_mem _ (sub h')⟩
      obtain ⟨u,v⟩ := inside r h
      exact ⟨List.mem_cons_of_mem _ u,fun _ h' => List.mem_cons_of_mem _ (v h')⟩
    intro q
    rw [rows,on_cons,← eq,← b]
    simp only [Satisfies,List.mem_append,Option.mem_toList]
    exact ⟨fun g => ⟨fun r h => g r (.inl h),fun r h => g r (.inr h)⟩,
      fun ⟨g,k⟩ r h => h.elim (g r) (k r)⟩

private def small : List I → Bool
  | _::_::_::_::_ => false
  | _ => true

private theorem small_iff (xs : List I) : small xs = true ↔ xs.length ≤ 3 := by
  rcases xs with _|⟨_,xs⟩
  · simp [small]
  rcases xs with _|⟨_,xs⟩
  · simp [small]
  rcases xs with _|⟨_,xs⟩
  · simp [small]
  rcases xs with _|⟨_,xs⟩
  · simp [small]
  simp only [small,List.length_cons,Bool.false_eq_true,false_iff]
  omega

variable [DecidableEq I]

/-- Check freshness and count only up to the first forbidden fourth pin. -/
def orderM : List I → Meter Bool
  | [] => unitOp true
  | i::xs =>
    ((forAll xs fun j => unitOp (decide (i ≠ j))).and
      ((select xs fun j => unitOp (decide (G.edge i j))).localOp small)).and (orderM xs)

private theorem orderM_iff (xs : List I) :
    (G.orderM xs).out = true ↔ xs.Nodup ∧ G.WidthThree xs := by
  induction xs with
  | nil => simp [orderM,unitOp,WidthThree]
  | cons i xs ih =>
    have fresh : (forAll xs fun j => unitOp (decide (i ≠ j))).out = true ↔ i ∉ xs := by
      simp only [forAll,unitOp,List.all_eq_true,decide_eq_true_eq]
      exact ⟨fun h m => h i m rfl,fun h j m e => h (e.symm ▸ m)⟩
    simp only [orderM,Meter.and,Meter.both,Meter.localOp,Bool.and_eq_true,small_iff,
      fresh,ih,List.nodup_cons,WidthThree]
    change (_ ∧ (G.earlier i xs).length ≤ 3) ∧ _ ↔ _
    tauto

theorem orderM_steps (xs : List I) :
    (G.orderM xs).steps = 2*xs.length^2 + 3*xs.length + 1 := by
  induction xs with
  | nil => simp [orderM,unitOp]
  | cons i xs ih =>
    simp only [orderM,Meter.and,Meter.both,forAll,unitOp,select,Meter.localOp,
      cells_const,loop,ih,List.length_cons]
    ring

/-- The eager model charges program emission even on rejected inputs. -/
def checkedM (xs ys : List I) : Meter (Option (List (Step I))) :=
  ((G.orderM xs).and
    (forAll ys fun i => forAny xs fun j => unitOp (decide (i = j)))).both
      (G.programM xs) fun ok rs => if ok then some rs else none

def checked (xs ys : List I) := (G.checkedM xs ys).out

theorem checkedM_steps (xs ys : List I) :
    (G.checkedM xs ys).steps = 3*xs.length^2 + 5*xs.length + 4 +
      loop ys.length (loop xs.length 1) + (G.rows xs).length := by
  simp only [checkedM,Meter.both,Meter.and,forAll,forAny,unitOp,cells_const,
    orderM_steps,programM_steps]
  ring

theorem checked_iff {xs ys : List I} {rs : List (Step I)} :
    G.checked xs ys = some rs ↔
      xs.Nodup ∧ (∀ i ∈ ys, i ∈ xs) ∧ G.WidthThree xs ∧ rs = G.rows xs := by
  have cover : (forAll ys fun i => forAny xs fun j => unitOp (decide (i = j))).out = true ↔
      ∀ i ∈ ys, i ∈ xs := by
    simp [forAll,forAny,unitOp,List.all_eq_true,List.any_eq_true]
  simp only [checked,checkedM,Meter.both,Meter.and,programM_out]
  split
  · rename_i h
    rw [Bool.and_eq_true,orderM_iff,cover] at h
    rw [Option.some.injEq]
    exact ⟨fun e => ⟨h.1.1,h.2,h.1.2,e.symm⟩,fun h => h.2.2.2.symm⟩
  rename_i h
  rw [Bool.and_eq_true,orderM_iff,cover] at h
  simp only [reduceCtorEq]
  tauto

theorem checked_sound {xs ys : List I} {rs : List (Step I)}
    (full : ∀ i, i ∈ ys) (ok : G.checked xs ys = some rs) :
    Ordered rs ∧ ∀ q, Satisfies rs q ↔ G.Lengths q := by
  obtain ⟨nd,cover,small,rfl⟩ := G.checked_iff.mp ok
  obtain ⟨ord,_,spec⟩ := G.width_sound nd small
  exact ⟨ord,fun q => (spec q).trans (G.on_full (fun i => cover i (full i)) q)⟩

theorem checked_of_independent {xs : List I} {p : I → V} (ys : List I)
    (nd : xs.Nodup) (full : ∀ i, i ∈ xs) (ok : G.Independent p xs) :
    G.checked xs ys = some (G.rows xs) :=
  G.checked_iff.mpr ⟨nd,fun i _ => full i,G.width_of_independent nd ok,rfl⟩

assert_kernel_only width_of_independent
assert_kernel_only orderM_steps
assert_kernel_only checkedM_steps
assert_kernel_only checked_iff
assert_kernel_only checked_sound
assert_kernel_only checked_of_independent
end Net
end TetraStereo.Combinatorics.Universal.Packing
