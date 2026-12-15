import TetraStereo.Combinatorics.UniversalNoiseThreshold

/-!
# Costed construction of both report tests and the ambiguity threshold

Each test projects a single latent realization with the full list of
readings. The two tests are retained and shared with scale elimination.
The radius certificate shares one boundary computation with the tag.
-/
namespace TetraStereo.Combinatorics.Universal.Noise
open HexagonCage.Runtime Work Cell Energy.Scale Set
variable {α ι σ : Type}


variable (P : Sensor α ι) (t : ℕ) (A B : Formula α)

def matchFM (i : ι) : Meter (Formula (α ⊕ Report ι)) :=
  (renameEM Sum.inl (P.expr i)).localOp fun g =>
    Choice.Rate.within (g - Expr.var (.inr (.inl i))) (.var (.inr (.inr ())) * Expr.rat |P.width i|)

def channelCost (i : ι) := exprNodes (P.expr i) + 1

@[simp] theorem matchFM_out (i : ι) : (matchFM P i).out = matchF P i := by
  simp only [matchFM,Meter.localOp,renameEM_out,matchF]

theorem matchFM_steps (i : ι) : (matchFM P i).steps = channelCost P i := by
  simp only [matchFM,Meter.localOp,renameEM_steps,channelCost]

variable [DecidableEq α] [DecidableEq ι] (xs : List α) (is : List ι)

def acceptM :=
  ((renameFM Sum.inl A).both (budgetM (matchFM P) is t) Formula.and).next
    (someFM xs (Sum.inr ()))

def acceptCost :=
  formulaNodes A + budgetCost (channelCost P) is t + 1 + someCost xs (fitF P is t A) + 1

@[simp] theorem acceptM_out : (acceptM P t A xs is).out = accept P xs is t A := by
  simp only [acceptM,Meter.next,Meter.both,renameFM_out,budgetM_out,matchFM_out,
    someFM_out,accept,fitF]

theorem acceptM_steps : (acceptM P t A xs is).steps = acceptCost P t A xs is := by
  simp only [acceptM,Meter.next,Meter.both,renameFM_out,renameFM_steps,budgetM_out,
    budgetM_steps,matchFM_out,matchFM_steps,someFM_steps,acceptCost,fitF]

def annotateM (g : Formula Unit) :=
  ((reportM g).both (cutCoeffsM g) Prod.mk).next fun z =>
    (encodeRootM z.1.2 z.2).localOp (Prod.mk z.1.1)

def annotateCost (g : Formula Unit) :=
  reportCost g + cutCoeffsCost g + 1 + (encodeRootCost (boundary g) (cutCoeffs g) + 1) + 1

@[simp] theorem annotateM_out (g : Formula Unit) : (annotateM g).out = (classify g,rootCode g) := by
  simp only [annotateM,Meter.next,Meter.both,Meter.localOp,reportM_out,cutCoeffsM_out,
    encodeRootM_out,rootCode]

theorem annotateM_steps (g : Formula Unit) : (annotateM g).steps = annotateCost g := by
  simp only [annotateM,Meter.next,Meter.both,Meter.localOp,reportM_out,reportM_steps,
    cutCoeffsM_out,cutCoeffsM_steps,encodeRootM_steps,annotateCost]

def compileM :=
  ((acceptM P t A xs is).both (acceptM P t B xs is) Prod.mk).next fun p =>
    ((((unitOp (p.1.and p.2)).next (someFM is ())).localOp
      (Formula.le 0 (.var ())).and).next annotateM).localOp (Prod.mk p)

def compileCost :=
  let projection := 1 + someCost is (collisionF P t A B xs is) + 1 + 1
  let boundaryCost := annotateCost (unsafeF P t A B xs is)
  acceptCost P t A xs is + acceptCost P t B xs is + 1 + (projection + boundaryCost + 1 + 1) + 1

@[simp] theorem compileM_out : (compileM P t A B xs is).out =
    ((accept P xs is t A, accept P xs is t B), threshold P t A B xs is) := by
  simp only [compileM,Meter.next,Meter.both,Meter.localOp,unitOp,acceptM_out,someFM_out,
    annotateM_out,threshold,unsafeF,collisionF]

theorem compileM_steps : (compileM P t A B xs is).steps = compileCost P t A B xs is := by
  simp only [compileM,Meter.next,Meter.both,Meter.localOp,unitOp,acceptM_steps,acceptM_out,
    someFM_steps,someFM_out,annotateM_steps,compileCost,unsafeF,collisionF]

theorem compileM_spec [Fintype ι] (full : ∀ i, i ∈ xs) (all : ∀ i, i ∈ is) (nd : is.Nodup) :
    let m := compileM P t A B xs is
    (∀ z r, m.out.1.1.Holds (report z r) ↔ Explains P t A r z) ∧
    (∀ z r, m.out.1.2.Holds (report z r) ↔ Explains P t B r z) ∧
    Choice.Rate.Answer {r | 0 ≤ r ∧ ¬ Decodes P t A B r} m.out.2.1 m.out.2.2 ∧
    m.steps = compileCost P t A B xs is := by
  have e : {r | 0 ≤ r ∧ ¬ Decodes P t A B r} = {r | common P t A B r} := by
    ext r
    simp only [mem_setOf]
    by_cases h : 0 ≤ r
    · simp [h,decodes_iff P t A B h]
    exact iff_of_false (fun x => h x.1) (fun x => h x.1)
  simp only [compileM_out,compileM_steps,e]
  exact ⟨fun z r => accept_iff P t A r z all nd full,fun z r => accept_iff P t B r z all nd full,
    threshold_spec P t A B xs is full all nd,True.intro⟩

assert_kernel_only matchFM_out
assert_kernel_only matchFM_steps
assert_kernel_only acceptM_out
assert_kernel_only acceptM_steps
assert_kernel_only annotateM_out
assert_kernel_only annotateM_steps
assert_kernel_only compileM_out
assert_kernel_only compileM_steps
assert_kernel_only compileM_spec
end TetraStereo.Combinatorics.Universal.Noise
