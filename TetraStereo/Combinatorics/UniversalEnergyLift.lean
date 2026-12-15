import TetraStereo.Combinatorics.UniversalEnergyTopology
import TetraStereo.Combinatorics.UniversalPotentialContinuous

/-!
# Energy queries with auxiliary variables

The radius and every geometric comparison are computed in the original
coordinates. Graph witnesses are independent between placements. The
centre and all competitors must be in the actual domain of the potential.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
variable {α β : Type}

theorem delta_rename (r : α → β) (fs : List (Expr α)) (x y : β → ℝ) :
    delta (fs.map (Expr.rename r)) x y = delta fs (x ∘ r) (y ∘ r) := by
  induction fs with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,delta_cons,Expr.eval_rename,ih]

theorem split_elim (x : α ⊕ β → ℝ) :
    Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
  funext i
  cases i <;> rfl

variable (D T : Formula α) (p : Potential α) (fs : List (Expr α))

def lift : System (α ⊕ p.Aux) :=
  ⟨.and (D.rename Sum.inl) p.finiteGraph,T.rename Sum.inl,
    p.finiteOutput,fs.map (Expr.rename Sum.inl)⟩

def allowed (x : α → ℝ) := D.Holds x ∧ p.Defined x

theorem project (x : α ⊕ p.Aux → ℝ)
    (h : ((D.rename (β := α ⊕ p.Aux) Sum.inl).and p.finiteGraph).Holds x) :
    allowed D p (x ∘ Sum.inl) ∧ p.val (x ∘ Sum.inl) = p.finiteOutput.eval x := by
  have hv := p.finite_sound (x ∘ Sum.inl) (x ∘ Sum.inr) (by rw [split_elim]; exact h.2)
  rw [split_elim] at hv
  exact ⟨⟨(Formula.holds_rename ..).mp h.1,hv.1⟩,hv.2⟩

theorem extend (x : α → ℝ) (h : allowed D p x) :
    ∃ u : α ⊕ p.Aux → ℝ, u ∘ Sum.inl = x ∧
      ((D.rename Sum.inl).and p.finiteGraph).Holds u := by
  obtain ⟨σ,hs⟩ := p.finite_complete x h.2
  exact ⟨Sum.elim x σ,rfl,(Formula.holds_rename ..).mpr h.1,hs⟩

theorem lift_iff (q : Request) :
    Found (lift D T p fs) q ↔
      Criterion (allowed D p) (fun x => T.Holds x) p.val (delta fs) q := by
  unfold Found lift Criterion
  simp only [Formula.holds_rename,delta_rename]
  constructor
  · rintro ⟨u,r,hr,hu,ht,hy⟩
    obtain ⟨ha,he⟩ := project D p u hu
    refine ⟨u ∘ Sum.inl,r,hr,ha,ht,?_⟩
    intro y h
    obtain ⟨v,rfl,hv⟩ := extend D p y h
    rw [he,(project D p v hv).2]
    exact hy v hv
  rintro ⟨x,r,hr,hx,ht,hy⟩
  obtain ⟨u,rfl,hu⟩ := extend D p x hx
  refine ⟨u,r,hr,hu,ht,?_⟩
  intro v hv
  obtain ⟨ha,he⟩ := project D p v hv
  rw [← he,← (project D p u hu).2]
  exact hy _ ha

def names (xs : List α) : List (α ⊕ p.Aux) :=
  xs.map Sum.inl ++ (List.finRange p.size).map Sum.inr

theorem names_full (xs : List α) (full : ∀ i, i ∈ xs) : ∀ j, j ∈ names p xs := by
  rintro (i|j) <;> simp [names,full,List.mem_finRange]

variable [DecidableEq α]

def problem (q : Request) (xs : List α) := query (lift D T p fs) q (names p xs)

theorem problem_iff (q : Request) (xs : List α) (full : ∀ i, i ∈ xs) :
    (problem D T p fs q xs).run = true ↔
      Criterion (allowed D p) (fun x => T.Holds x) p.val (delta fs) q := by
  rw [problem,run_iff _ _ _ (names_full p xs full),lift_iff]

assert_kernel_only project
assert_kernel_only extend
assert_kernel_only lift_iff
assert_kernel_only problem_iff
end TetraStereo.Combinatorics.Universal.Energy
