import TetraStereo.Combinatorics.FourLawUOutput

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve
/-- Executable front end. No source word, orientation, stabilizer or basis is supplied. -/
def program {n : ℕ} [NeZero n] (input : Data n) : Finset (Word n) := decode input

#eval (program (n := 3) (fun _ => 0)).card

theorem program_sound {p : ℕ} [Fact p.Prime] (hp : Odd p) (x : Word p) :
    program (parityCounts 6 x) ⊆ views x := exact_output hp x

assert_kernel_only program_sound
end TetraStereo.Four.Law.Spectral.Anchor.Resolve
