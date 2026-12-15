import TetraStereo.Combinatorics.UniversalHingePlace
import TetraStereo.Combinatorics.UniversalHingeGeneric

/-!
# Arbitrary junction topology with two-terminal pieces

Different pieces interact only at their labelled endpoints. For pieces
without direct terminal bonds, even a degenerate junction prototype is
enough. Any extra open condition on the junction positions is preserved.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

structure Piece (I : Type) where
  a : I
  b : I
  net : Net

variable {I : Type}

def Feasible (E : List (Piece I)) (p : I → V) :=
  ∀ e ∈ E, e.net.Fits ‖p e.a - p e.b‖

def Indirect (E : List (Piece I)) := ∀ e ∈ E, e.net.direct = false

/-- Each occurrence of a piece supplies its own list of interior atoms.
Only the junction positions are looked up in the common map. -/
inductive Assembly (p : I → V) : List (Piece I) → List V → List (V × V) → Prop
  | nil : Assembly p [] [] []
  | cons {e : Piece I} {E xs ys es fs}
      (h : e.net.Pose (p e.a) (p e.b) xs es) (t : Assembly p E ys fs) :
      Assembly p (e::E) (ys ++ xs) (es ++ fs)

variable {E : List (Piece I)} {p : I → V} {xs : List V} {es : List (V × V)}

theorem Assembly.feasible (h : Assembly p E xs es)
    (nd : xs.Nodup) (away : ∀ i, p i ∉ xs) (inj : Function.Injective p)
    (proper : ∀ e ∈ E, e.a ≠ e.b) (turn : Net.Turns es) : Feasible E p := by
  induction h with
  | nil => simp [Feasible]
  | @cons e E xs ys es fs g t ih =>
    have v := List.nodup_append.mp nd
    have dis (i : I) : p i ∉ xs := fun m => away i (List.mem_append_right _ m)
    have sub : (xs ++ [p e.a,p e.b]).Nodup := by
      refine List.nodup_append.mpr ⟨v.2.1,by simp [inj.ne (proper e (by simp))],?_⟩
      intro x hx y hy eq
      subst y
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl <;> exact dis _ hx
    have rest := ih v.1 (fun i m => away i (List.mem_append_left _ m)) (fun k m =>
      proper k (List.mem_cons_of_mem _ m)) (fun u v => turn (List.mem_append_right _ u)
        (List.mem_append_right _ v))
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact g.fits sub (fun u v => turn (List.mem_append_left _ u) (List.mem_append_left _ v))
    exact rest k hk

theorem grow (fit : Feasible E p) (G : Scene) (c : Clean G) (nd : G.sites.Nodup)
    (links : ∀ e ∈ E, G.Links (p e.a) (p e.b)) :
    ∃ H xs es, Assembly p E xs es ∧ Growth G H xs es := by
  induction E generalizing G with
  | nil => exact ⟨G,[],[],.nil,c,rfl,nd,List.Subset.refl _,List.nil_subset _⟩
  | cons e E ih =>
    obtain ⟨H,xs,es,a,g⟩ := Net.place (fit e (by simp)) c nd (links e (by simp))
    obtain ⟨K,ys,fs,b,h⟩ := ih (fun k m => fit k (List.mem_cons_of_mem _ m)) H g.clean g.nd
      (fun k m => g.link (links k (List.mem_cons_of_mem _ m)))
    exact ⟨K,_,_,.cons a b,g.chain h⟩

theorem feasible_open (h : Indirect E) : IsOpen {p : I → V | Feasible E p} := by
  induction E with
  | nil => simp [Feasible]
  | cons e E ih =>
    have tail := ih (fun k m => h k (List.mem_cons_of_mem _ m))
    let d := fun p : I → V => ‖p e.a - p e.b‖
    have cont : Continuous d := by unfold d; fun_prop
    have head : IsOpen {p : I → V | e.net.Fits (d p)} := by
      simp_rw [← Net.solve_iff]
      cases eq : e.net.solve with
      | none => simp
      | some w =>
        obtain ⟨lo,hi⟩ := Net.solve_open eq (h e (by simp))
        simp [Window.Holds,lo,hi,Set.setOf_and]
        exact (isOpen_lt continuous_const cont).inter
          ((isOpen_lt continuous_const cont).inter (isOpen_lt cont continuous_const))
    simpa [Feasible,d,Set.setOf_and] using head.inter tail

variable [Fintype I] [DecidableEq I]

def Built (E : List (Piece I)) (p : I → V) :=
  (∀ e ∈ E, e.a ≠ e.b) ∧ Function.Injective p ∧
    ∃ xs es, Assembly p E xs es ∧ Net.Drawing (xs ++ (completeScene p).sites) es

theorem Built.feasible (b : Built E p) : Feasible E p := by
  obtain ⟨pr,inj,xs,es,a,nd,turn,_⟩ := b
  have u := List.nodup_append.mp nd
  exact a.feasible u.1 (fun i m => u.2.2 _ m _ (complete_site p i) rfl) inj pr
    (fun g k => turn (.inl g) (.inl k))

theorem Feasible.build (f : Feasible E p) (inj : Function.Injective p)
    (clean : Clean (completeScene p)) : Built E p := by
  have proper (e) (m : e ∈ E) : e.a ≠ e.b := fun eq =>
    sub_ne_zero.mp (norm_pos_iff.mp (Net.fits_pos (f e m))) (congrArg p eq)
  have nd : (completeScene p).sites.Nodup := (Finset.nodup_toList _).map inj
  obtain ⟨_,xs,es,a,g⟩ := grow f _ clean nd (fun e m => complete_links p (proper e m))
  exact ⟨proper,inj,xs,es,a,g.drawing⟩

theorem assembly_open (h : Indirect E) {U : Set (I → V)} (ho : IsOpen U) :
    (∃ p ∈ U, Feasible E p) ↔ ∃ p ∈ U, Built E p := by
  constructor
  · rintro ⟨p,m,f⟩
    obtain ⟨y,⟨n,g⟩,i,c⟩ := generic_open (ho.inter (feasible_open h)) (p:=p) ⟨m,f⟩
    exact ⟨y,n,Feasible.build g i c⟩
  rintro ⟨p,m,b⟩
  exact ⟨p,m,b.feasible⟩

theorem assembly_iff (h : Indirect E) : (∃ p, Feasible E p) ↔ ∃ p, Built E p := by
  simpa using assembly_open h isOpen_univ

assert_kernel_only Assembly.feasible
assert_kernel_only grow
assert_kernel_only feasible_open
assert_kernel_only Built.feasible
assert_kernel_only Feasible.build
assert_kernel_only assembly_open
assert_kernel_only assembly_iff
end
end TetraStereo.Combinatorics.Universal.Hinge
