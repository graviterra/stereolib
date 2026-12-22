import TetraStereo.Gaussian.PrimaryChambers
import TetraStereo.Gaussian.PrimaryPasting

/-!
# Graviterra — the two-chamber projection and literal event locality

The projection onto one chamber is central in the diagonal algebra.
Its two conditional ranks on the fixed global carrier have disjoint
primary supports. The old relations stable under coordinate cuts admit
arbitrary coordinate partitions. The projected rank agreement used for
pasting is proved here on actual h-wire observations.
-/

noncomputable section
namespace Graviterra.Primary.Chambers
open LinearMap Polynomial Wire
variable {K I J : Type*} [Field K] {h : ℕ}

def spectrum (K : Type*) [Field K] (b : Bool) : K := cond b 1 0

theorem spectrum_injective : Function.Injective (spectrum K) := by
  rintro (_|_) (_|_) <;> simp [spectrum]

theorem commute (u v x : I → K) : diagonal u (diagonal v x) = diagonal v (diagonal u x) := by
  funext i
  simp only [diagonal_apply,mul_left_comm]

theorem projection (K : Type*) [Field K] :
    let T := diagonal (spectrum K)
    T * T = T ∧ (∀ v : Bool → K, Commute T (diagonal v)) ∧
    ∀ b : Bool, (localRank (spectrum K) b).law (roots (spectrum K))
        (distinct _ spectrum_injective) = Law.companion b 0 := by
  refine ⟨?_,fun v => LinearMap.ext (commute _ v),local_law _ spectrum_injective⟩
  apply LinearMap.ext
  intro x
  funext i
  rw [Module.End.mul_apply,diagonal_apply,diagonal_apply]
  cases i <;> simp [spectrum]

theorem not_strict (K : Type*) [Field K] (b : Bool) :
    ¬ (localRank (spectrum K) b).Strict := by
  let u := spectrum K
  let p := roots u (!b)
  let R := localRank u b
  have h : point K (!b) ∈ ker (aeval (diagonal u) p) := by
    rw [point_kernel]
    simp [p,roots]
  have nz : ⊥ < ker (aeval (diagonal u) p) :=
    bot_lt_iff_ne_bot.mpr (by intro e; rw [e,Submodule.mem_bot] at h; exact point_ne _ h)
  intro strict
  have pos := strict (show R.ok ⊥ by simpa using R.kernel 1) (R.kernel p) nz
  have ne : point K b ∉ ker (aeval (diagonal u) p) := by
    rw [point_kernel]
    cases b <;> simp [p,roots,u,spectrum]
  have v : R.r (ker (aeval (diagonal u) p)) = 0 := if_neg ne
  exact pos.ne (R.bot.trans v.symm)

open Classical in
def cut (K : Type*) [Field K] (s : Set I) : Module.End K (I → K) :=
  diagonal (fun i => if i ∈ s then 1 else 0)

open Classical in
theorem cut_apply (s : Set I) (x : I → K) (i : I) :
    cut K s x i = if i ∈ s then x i else 0 := by
  by_cases e : i ∈ s <;> simp [cut,diagonal_apply,e]

theorem twice (s : Set I) (x : I → K) : cut K s (cut K s x) = cut K s x := by
  funext i
  by_cases h : i ∈ s <;> simp [cut_apply,h]

theorem separate {w : I → J} {i j : J} (ne : i ≠ j) (x : I → K) :
    cut K {b | w b = i} (cut K {b | w b = j} x) = 0 := by
  funext b
  by_cases h : w b = i
  · simp [cut_apply,h,ne]
  simp [cut_apply,h]

def events (K : Type*) [Field K] (h : ℕ) (w : I → J) :
    Wire.Events K (I → K) (I → K) J h where
  p j := probe (cut K {b | w b = j})
  q j := cut K {b | w b = j}
  pp _ x := funext (fun i => twice _ (x i))
  qq _ := twice _
  px := fun {_ _} ne x => funext (fun i => separate (w := w) ne (x i))
  qx := fun {_ _} ne x => separate ne x
  separates y z := by
    funext i
    simpa [cut_apply] using congrFun (z (w i)) i

theorem diagonal_commutes (h : ℕ) (w : I → J) (u : I → K) :
    (events K h w).commutes (diagonal u) :=
  fun _ x => funext fun i => commute _ u (x i)

def mask (K : Type*) [Field K] (h : ℕ) (s : Set I) : Module.End K (Bundle h (I → K) (I → K)) :=
  ((probe (cut K s)).prodMap (probe (cut K s))).prodMap (cut K s)

def old (M : Relation K (I → K) (I → K) h) : Prop :=
  ∀ s : Set I, ∀ z ∈ M, mask K h s z ∈ M

theorem mask_commutes (s t : Set I) (z : Bundle h (I → K) (I → K)) :
    mask K h s (mask K h t z) = mask K h t (mask K h s z) :=
  Prod.ext (Prod.ext (funext fun k => commute _ _ (z.1.1 k))
    (funext fun k => commute _ _ (z.1.2 k))) (commute _ _ z.2)

theorem pullback {M : Relation K (I → K) (I → K) h} (ok : old M) (s : Set I) :
    old (M.comap (mask K h s)) := by
  intro t z hz
  rw [Submodule.mem_comap,mask_commutes]
  exact ok _ _ hz

theorem output {M : Relation K (I → K) (I → K) h} (ok : old M)
    (s : Set I) (u : I → K) : (run M (diagonal u)).map (cut K s) ≤ run M (diagonal u) := by
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨x,hx⟩ := mem_run.mp hy
  have a := ok s _ hx
  have e : probe (cut K s) (probe (diagonal u) x) = probe (diagonal u) (probe (cut K s) x) :=
    funext fun k => commute _ _ (x k)
  change ((probe (cut K s) x,probe (cut K s) (probe (diagonal u) x)),cut K s y) ∈ M at a
  rw [e] at a
  exact mem_run.mpr ⟨_,a⟩

variable [DecidableEq I]

theorem localize {M : Relation K (I → K) (I → K) h} (ok : old M)
    {s : Set I} {i : I} (hi : i ∈ s) (u : I → K) :
    val i ((run M (diagonal u)).map (cut K s)) = val i (run M (diagonal u)) := by
  classical
  have c : cut K s (point K i) = point K i := by
    funext j
    by_cases eq : j = i
    · simp [cut_apply,eq,hi]
    simp [cut_apply,point,eq]
  have e : point K i ∈ (run M (diagonal u)).map (cut K s) ↔ point K i ∈ run M (diagonal u) :=
    ⟨fun h => output ok s u h,fun h => ⟨_,h,c⟩⟩
  simp only [val,e]

end Graviterra.Primary.Chambers

#print axioms Graviterra.Primary.Chambers.projection
#print axioms Graviterra.Primary.Chambers.not_strict
#print axioms Graviterra.Primary.Chambers.localize
