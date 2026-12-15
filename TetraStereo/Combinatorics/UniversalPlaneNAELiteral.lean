import TetraStereo.Combinatorics.UniversalPlaneNAEFrame

/-!
# Literal polarity from distinctness alone

The positive literal reads the assigned bit. The negative literal reads
its complement. In a normalized placement the two labels have identical
first and second coordinates, so injectivity supplies the complement
without a distance or angular request.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.NAE

open HexagonStrip
variable {n : ℕ}

def eval (s : Fin n → Bool) (l : Literal n) : Bool :=
  if l.2 then !s l.1 else s l.1

def bits (s : Fin n → Bool) : Label n → Bool := Sum.elim (fun _ => false) (eval s)

def extract (f : Label n → Bool) (i : Fin n) : Bool := f (.inr (i,false))

theorem eval_mate (s : Fin n → Bool) (l : Literal n) : eval s (mate l) = !eval s l := by
  rcases l with ⟨i,b⟩
  cases b <;> simp [mate,eval]

theorem t_mate (l : Literal n) : t (mate l) = t l := rfl

theorem extracted (s : Fin n → Bool) : extract (bits s) = s := rfl

theorem mate_forced (f : Label n → Bool) (inj : Function.Injective (point f)) (l : Literal n) :
    f (.inr (mate l)) = !f (.inr l) := by
  have diff : f (.inr (mate l)) ≠ f (.inr l) := by
    intro eq
    have same : point f (.inr (mate l)) = point f (.inr l) := by
      simp only [point,X,Y,Z,t_mate,eq]
    have bad : mate l = l := Sum.inr.inj (inj same)
    have e := congrArg Prod.snd bad
    simp [mate] at e
  cases h : f (.inr l) <;> cases g : f (.inr (mate l)) <;> simp_all

theorem decoded (f : Label n → Bool) (inj : Function.Injective (point f)) :
    point f = point (bits (extract f)) := by
  funext i
  cases i with
  | inl _ => rfl
  | inr l =>
    obtain ⟨i,b⟩ := l
    cases b with
    | false => rfl
    | true =>
      have e : f (.inr (i,true)) = bits (extract f) (.inr (i,true)) :=
        mate_forced f inj (i,false)
      simp only [point,Z,e]

private theorem sign_injective : Function.Injective sign := by
  intro a b h
  cases a <;> cases b <;> first | rfl | norm_num [sign] at h

theorem distinct (s : Fin n → Bool) : Function.Injective (point (bits s)) := by
  intro i j eq
  have x : (X i:ℝ) = X j := congrArg (fun v : V => v 0) eq
  have y : (Y i:ℝ) = Y j := congrArg (fun v : V => v 1) eq
  have z : Z (bits s) i = Z (bits s) j := congrArg (fun v : V => v 2) eq
  have nz (l : Literal n) : Z (bits s) (.inr l) ≠ 0 := by
    cases h : bits s (.inr l) <;> norm_num [Z,sign,h]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      fin_cases i <;> fin_cases j <;>
        first | rfl | solve | norm_num [X,Fin.ext_iff] at x | norm_num [Y,Fin.ext_iff] at y
    | inr j => exact (nz j z.symm).elim
  | inr i =>
    cases j with
    | inl j => exact (nz i z).elim
    | inr j =>
      obtain ⟨i,u⟩ := i
      obtain ⟨j,v⟩ := j
      have ij : i = j := Fin.ext (by simpa [X,t] using x)
      subst j
      have h : eval s (i,u) = eval s (i,v) := sign_injective z
      cases u <;> cases v <;> simp [eval] at h ⊢

assert_kernel_only extracted
assert_kernel_only eval_mate
assert_kernel_only mate_forced
assert_kernel_only decoded
assert_kernel_only distinct

end TetraStereo.Combinatorics.UniversalStereo.Plane.NAE
