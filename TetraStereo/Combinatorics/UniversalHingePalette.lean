import TetraStereo.Combinatorics.UniversalHingeAssembly
import TetraStereo.Combinatorics.UniversalHingeRoom
import TetraStereo.Combinatorics.UniversalHingeFiveSharp

/-!
# Two five-point prototypes for networks with individually prescribed lengths

Five junctions need not be equidistant. Either all the windows allow
shortening, or one relabelled pair has enough room for two tetrahedra
reflected across a common face. A four-colouring always works with the
second prototype, leaving one apex unused.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

namespace Palette

def poles (i j : Fin 5) := i.val < 2 ∧ j.val < 2

def twin (x y z : ℝ) : Fin 5 → V :=
  ![!₂[0,0,z], !₂[0,0,-z], !₂[2*x,0,0], !₂[-x,y,0], !₂[-x,-y,0]]

def long (t : ℝ) := twin (Real.sqrt (t^2/12)) (t/2) (Real.sqrt (2*t^2/3))
def short (t : ℝ) := Five.bipyramid (Real.sqrt (t^2/12)) (t/2)

private theorem coord (a b : V) : ‖a-b‖^2 =
    (a 0-b 0)^2 + (a 1-b 1)^2 + (a ⟨2,by decide⟩-b ⟨2,by decide⟩)^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [Fin.sum_univ_succ]
  ring

private theorem twin_sq {x y z t : ℝ} (hx : x^2 = t^2/12) (hy : y^2 = t^2/4)
    (i j : Fin 5) (ne : i ≠ j) :
    ‖twin x y z i - twin x y z j‖^2 =
      if i.val < 2 then (if j.val < 2 then 4*z^2 else t^2/3+z^2)
      else (if j.val < 2 then t^2/3+z^2 else t^2) := by
  rw [coord]
  fin_cases i <;> fin_cases j <;> first
    | exact False.elim (ne rfl)
    | norm_num [twin]; linarith only [hx,hy]

variable {t : ℝ} {i j : Fin 5}

theorem long_sq (ne : i ≠ j) (t : ℝ) :
    ‖long t i-long t j‖^2 = if i.val < 2 ∧ j.val < 2 then 8*t^2/3 else t^2 := by
  rw [long,twin_sq (t:=t) (Real.sq_sqrt (by positivity)) (by ring) i j ne,
    Real.sq_sqrt (by positivity)]
  split_ifs <;> first | ring1 | grind

theorem long_range (ht : 0 < t) (ne : i ≠ j) :
    t ≤ ‖long t i-long t j‖ ∧ ‖long t i-long t j‖ ≤ 5*t/3 := by
  have h := long_sq ne t
  split at h <;> constructor <;> nlinarith [norm_nonneg (long t i-long t j)]

theorem long_eq (ht : 0 < t) (ne : i ≠ j) (h : ¬ poles i j) : ‖long t i-long t j‖ = t := by
  have sq := long_sq ne t
  unfold poles at h
  rw [if_neg h] at sq
  nlinarith [norm_nonneg (long t i-long t j)]

theorem short_range (ht : 0 < t) (ne : i ≠ j) :
    2*t/3 < ‖short t i-short t j‖ ∧ ‖short t i-short t j‖ ≤ t := by
  have h := twin_sq (t:=t) (Real.sq_sqrt (by positivity)) (y:=t/2) (by ring) (z:=t/2) i j ne
  change 2*t/3 < ‖twin _ (t/2) (t/2) i-twin _ (t/2) (t/2) j‖ ∧
    ‖twin _ (t/2) (t/2) i-twin _ (t/2) (t/2) j‖ ≤ t
  have nn := norm_nonneg (short t i-short t j)
  unfold short Five.bipyramid at nn
  unfold twin at h ⊢
  split_ifs at h <;> constructor <;> nlinarith

variable {I : Type} {E : List (Piece I)}

/-- Only a pair of colours used for an exceptional long span needs a
special check. With four colours we can leave an apex unused. -/
def Separates (E : List (Piece I)) :=
  ∀ e ∈ E, ∃ c : I → Fin 5, ∀ f ∈ E,
    c f.a ≠ c f.b ∧ (poles (c f.a) (c f.b) → f = e)

theorem four {c : I → Fin 4} (proper : ∀ e ∈ E, c e.a ≠ c e.b) : Separates E := by
  intro e _
  refine ⟨fun i => (c i).succ,fun f m => ⟨fun g => proper f m (Fin.succ_injective _ g),?_⟩⟩
  intro h
  simp only [poles,Fin.val_succ] at h
  have ne := proper f m
  omega

def active (E : List (Piece I)) := {i | ∃ e ∈ E, i = e.a ∨ i = e.b}

theorem five {c : I → Fin 5} (inj : Set.InjOn c (active E))
    (proper : ∀ e ∈ E, e.a ≠ e.b)
    (simple : ∀ e ∈ E, ∀ f ∈ E,
      (e.a = f.a ∧ e.b = f.b) ∨ (e.a = f.b ∧ e.b = f.a) → f = e) : Separates E := by
  intro e m
  let u := Equiv.swap (c e.a) 0
  let v := Equiv.swap (u (c e.b)) 1
  let d := fun i => v (u (c i))
  have left (f) (n : f ∈ E) : f.a ∈ active E := ⟨f,n,Or.inl rfl⟩
  have right (f) (n : f ∈ E) : f.b ∈ active E := ⟨f,n,Or.inr rfl⟩
  have nd : Set.InjOn d (active E) := fun _ a _ b eq => inj a b (u.injective (v.injective eq))
  have distinct (f) (n : f ∈ E) : d f.a ≠ d f.b :=
    fun eq => proper f n (nd (left f n) (right f n) eq)
  have ea : u (c e.a) = 0 := Equiv.swap_apply_left ..
  have eb : u (c e.b) ≠ 0 := ea ▸ u.injective.ne (fun eq => proper e m (inj (left e m) (right e m) eq.symm))
  have a : d e.a = 0 := by
    unfold d
    rw [ea]
    exact Equiv.swap_apply_of_ne_of_ne eb.symm (by decide)
  have b : d e.b = 1 := Equiv.swap_apply_left ..
  refine ⟨d,fun f n => ⟨distinct f n,fun h => simple e m f n ?_⟩⟩
  have ne := distinct f n
  unfold poles at h
  rcases (show d f.a = 0 ∧ d f.b = 1 ∨ d f.a = 1 ∧ d f.b = 0 from by omega) with g|g
  · exact Or.inl ⟨nd (left e m) (left f n) (a.trans g.1.symm),
      nd (right e m) (right f n) (b.trans g.2.symm)⟩
  exact Or.inr ⟨nd (left e m) (right f n) (a.trans g.2.symm),
    nd (right e m) (left f n) (b.trans g.1.symm)⟩

theorem prototype (ht : 0 < t) (sep : Separates E) (room : ∀ e ∈ E, Room t e.net) :
    ∃ p, Feasible E p := by
  by_cases all : ∀ e ∈ E, ∀ d : ℝ, 2*t/3 < d → d ≤ t → e.net.Fits d
  · rcases E with _|⟨e,E⟩
    · exact ⟨fun _ => 0,by simp [Feasible]⟩
    obtain ⟨c,h⟩ := sep e (List.mem_cons_self ..)
    refine ⟨fun i => short t (c i),fun f m => ?_⟩
    obtain ⟨l,r⟩ := short_range ht (h f m).1
    exact all f m _ l r
  push Not at all
  obtain ⟨e,m,d,l,r,bad⟩ := all
  obtain ⟨c,h⟩ := sep e m
  refine ⟨fun i => long t (c i),fun f n => ?_⟩
  by_cases pole : poles (c f.a) (c f.b)
  · have eq := (h f n).2 pole
    subst f
    obtain ⟨a,b⟩ := long_range ht (h e m).1
    exact ((room e m).2.2.resolve_left fun g => bad (g d l r)) _ a b
  rw [long_eq ht (h f n).1 pole]
  exact (room f n).2.1

theorem realize [Fintype I] [DecidableEq I] (ht : 0 < t) (sep : Separates E)
    (room : ∀ e ∈ E, Room t e.net) : ∃ p, Built E p :=
  (assembly_iff (E:=E) (fun e m => (room e m).1)).mp (prototype ht sep room)

assert_kernel_only long_range
assert_kernel_only short_range
assert_kernel_only four
assert_kernel_only five
assert_kernel_only prototype
assert_kernel_only realize
end Palette
end
end TetraStereo.Combinatorics.Universal.Hinge
