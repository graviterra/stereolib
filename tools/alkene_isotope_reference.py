"""Reversibly mark one carrier per end of an ordinary C=C to read its literal geometry.

Atom indices refer to the hydrogen-expanded input in RDKit atom order. Tracer
choices can depend on that order. A descriptor belongs to the marked derivative.
"""

from dataclasses import dataclass
from itertools import combinations

from rdkit import Chem

from alkene_pairing_action import _Graph
from polycyclic_alkene_priority import Reading, read


# An explicit finite menu of physical nuclides. Some are radioactive.
_TRACERS = {1: (2, 3), 5: (11,), 6: (13, 14), 7: (15,), 8: (17, 18),
            9: (20,), 16: (33, 34, 36), 17: (37,), 35: (81,), 53: (129,)}


def _clear_cip_cache(mol):
    for site in (*mol.GetAtoms(), *mol.GetBonds()):
        for key in ("_CIPCode", "_CIPRank"):
            if site.HasProp(key):
                site.ClearProp(key)
    if mol.HasProp("_StereochemDone"):
        mol.ClearProp("_StereochemDone")


@dataclass(frozen=True)
class Substitution:
    atom: int
    original_isotope: int
    new_isotope: int


@dataclass(frozen=True)
class IsotopeReference:
    derivative: Chem.Mol
    substitutions: tuple[Substitution, ...]
    reading: Reading

    def restore(self) -> Chem.Mol:
        """Return an explicit-H copy with every recorded isotope restored."""
        restored = Chem.Mol(self.derivative)
        for step in self.substitutions:
            atom = restored.GetAtomWithIdx(step.atom)
            if atom.GetIsotope() != step.new_isotope:
                raise ValueError("Derivative no longer carries the recorded isotope")
            atom.SetIsotope(step.original_isotope)
        _clear_cip_cache(restored)
        return restored

    def same_side(self, left: int, right: int) -> bool:
        """Decode the original relation of two named carriers from the derivative."""
        a, b = self.reading.ends
        if left not in a.ligands or right not in b.ligands:
            raise ValueError("Expected one carrier at each end, in input bond order")
        if self.reading.descriptor not in ("E", "Z"):
            raise ValueError("A literal focus-bond geometry is required for this reading")
        return (self.reading.descriptor == "Z") ^ (a.senior != left) ^ (b.senior != right)


def _substitution(mol, index, ports):
    atom = mol.GetAtomWithIdx(index)
    element = atom.GetAtomicNum()
    table = Chem.GetPeriodicTable()
    # At a shared carrier the tracer must exceed both same-element partners.
    neighbors = {v for pair in ports if index in pair for v in pair}
    masses = []
    for v in neighbors:
        other = mol.GetAtomWithIdx(v)
        if other.GetAtomicNum() == element:
            isotope = other.GetIsotope()
            mass = table.GetMassForIsotope(element, isotope) if isotope else table.GetAtomicWeight(element)
            if mass <= 0:
                raise ValueError(f"Unknown isotope {isotope} on carrier {v}")
            masses.append(mass)
    for tracer in _TRACERS[element]:
        if table.GetMassForIsotope(element, tracer) > max(masses):
            return Substitution(index, atom.GetIsotope(), tracer)
    return None


def isotope_reference(mol: Chem.Mol, bond_index: int, *, max_states=100_000) -> IsotopeReference:
    """Choose the smallest available direct cover and rank the modified ligands.

    Input tetrahedral and alkene carrier records must already be normalized.
    An unspecified focus stays unspecified. Coordinates are retained as supplied.
    Added H atoms become explicit and obtain coordinates if a conformer exists.
    """
    graph = _Graph(mol, bond_index)
    base = Chem.Mol(mol)
    Chem.SanitizeMol(base)
    derivative = Chem.AddHs(base, addCoords=True)
    atoms = tuple(dict.fromkeys((*graph.ports[0], *graph.ports[1])))
    choices = {i: _substitution(derivative, i, graph.ports) for i in atoms}
    for count in (1, 2):
        for marked in combinations(atoms, count):
            if not all(len(set(pair).intersection(marked)) == 1 for pair in graph.ports):
                continue
            steps = tuple(choices[i] for i in marked)
            if None in steps:
                continue
            for step in steps:
                derivative.GetAtomWithIdx(step.atom).SetIsotope(step.new_isotope)
            _clear_cip_cache(derivative)
            reading = read(derivative, bond_index=bond_index, max_states=max_states)
            if any(end.senior is None for end in reading.ends):
                raise ValueError("Could not determine both isotope-derivative priorities")
            return IsotopeReference(derivative, steps, reading)
    raise ValueError("No available heavier tracer cover for these carriers")
