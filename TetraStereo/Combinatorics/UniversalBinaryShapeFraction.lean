import TetraStereo.Combinatorics.UniversalBinaryShapePad
import TetraStereo.Combinatorics.UniversalBinaryRational

/-!
# Gate-count and width invariance for binary rational operations

The three input widths, not the numerical values or their signs, fix
the exact number of gates and all three output widths. The result does
not require valid denominators.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonCage.Runtime

theorem add_same {a b c d : Word} (h : a.length = c.length) (k : b.length = d.length) :
    (add a b).out.length = (add c d).out.length ∧ (add a b).steps = (add c d).steps := by
  simp only [(add_size _ _).1, (add_size _ _).2, h, k, and_self]

theorem less_same {a b c d : Word} (h : a.length = c.length) (k : b.length = d.length) :
    (less a b).steps = (less c d).steps := by
  rw [less_cost, less_cost, h, k]

theorem equal_same {a b c d : Word} (h : a.length = c.length) (k : b.length = d.length) :
    (equal a b).steps = (equal c d).steps := by
  simp only [equal, less_cost, h, k]

theorem product_same {a b c d : Word} (h : a.length = c.length) (k : b.length = d.length) :
    (mul a b).out.length = (mul c d).out.length ∧ (mul a b).steps = (mul c d).steps :=
  ⟨by rw [mul_size, mul_size, h, k], mul_same h k⟩

namespace Fraction

private theorem pair_same {a b c d e f g j : Word}
    (h : a.length = e.length) (k : b.length = f.length)
    (l : c.length = g.length) (m : d.length = j.length) :
    (pair a b c d).out.length = (pair e f g j).out.length ∧
    (pair a b c d).steps = (pair e f g j).steps := by
  obtain ⟨p, u⟩ := product_same h k
  obtain ⟨q, v⟩ := product_same l m
  obtain ⟨s, w⟩ := add_same p q
  exact ⟨s, congrArg₂ Nat.add (congrArg₂ Nat.add u v) w⟩

private theorem assemble_same {p n d p' n' d' : Meter Word}
    (hp : p.out.length = p'.out.length ∧ p.steps = p'.steps)
    (hn : n.out.length = n'.out.length ∧ n.steps = n'.steps)
    (hd : d.out.length = d'.out.length ∧ d.steps = d'.steps) :
    (assemble p n d).out.shape = (assemble p' n' d').out.shape ∧
    (assemble p n d).steps = (assemble p' n' d').steps := by
  simp only [assemble, shape, hp.1, hn.1, hd.1, hp.2, hn.2, hd.2, and_self]

variable {x y z w : Fraction}

theorem plus_same (h : x.shape = z.shape) (k : y.shape = w.shape) :
    (plus x y).out.shape = (plus z w).out.shape ∧ (plus x y).steps = (plus z w).steps := by
  simp only [shape, Prod.mk.injEq] at h k
  exact assemble_same (pair_same h.1 k.2.2 h.2.2 k.1)
    (pair_same h.2.1 k.2.2 h.2.2 k.2.1) (product_same h.2.2 k.2.2)

theorem minus_same (h : x.shape = z.shape) (k : y.shape = w.shape) :
    (minus x y).out.shape = (minus z w).out.shape ∧ (minus x y).steps = (minus z w).steps := by
  apply plus_same h
  simp only [shape, Prod.mk.injEq] at k
  simp only [flip, shape, k.1, k.2.1, k.2.2]

theorem times_same (h : x.shape = z.shape) (k : y.shape = w.shape) :
    (times x y).out.shape = (times z w).out.shape ∧ (times x y).steps = (times z w).steps := by
  simp only [shape, Prod.mk.injEq] at h k
  exact assemble_same (pair_same h.1 k.1 h.2.1 k.2.1)
    (pair_same h.1 k.2.1 h.2.1 k.1) (product_same h.2.2 k.2.2)

theorem lt_same (h : x.shape = z.shape) (k : y.shape = w.shape) :
    (lt x y).steps = (lt z w).steps := by
  obtain ⟨s, t⟩ := minus_same h k
  simp only [shape, Prod.mk.injEq] at s
  exact congrArg₂ Nat.add t (less_same s.1 s.2.1)

theorem le_same (h : x.shape = z.shape) (k : y.shape = w.shape) :
    (le x y).steps = (le z w).steps :=
  congrArg (· + 1) (lt_same k h)

theorem eq_same (h : x.shape = z.shape) (k : y.shape = w.shape) :
    (eq x y).steps = (eq z w).steps := by
  obtain ⟨s, t⟩ := minus_same h k
  simp only [shape, Prod.mk.injEq] at s
  exact congrArg₂ Nat.add t (equal_same s.1 s.2.1)

assert_kernel_only add_same
assert_kernel_only less_same
assert_kernel_only equal_same
assert_kernel_only product_same
assert_kernel_only plus_same
assert_kernel_only minus_same
assert_kernel_only times_same
assert_kernel_only lt_same
assert_kernel_only le_same
assert_kernel_only eq_same
end Fraction
end TetraStereo.Combinatorics.Universal.Binary
