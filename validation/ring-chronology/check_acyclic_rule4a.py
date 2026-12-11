"""Generate or replay the isotope-free acyclic Rule 4a alkene on explicit 3D coordinates.

Run within a TetraStereo checkout. Files supplied to each reader carry no
wedge, parity, atom map, isotopic mass or data property. Atom numbers are
zero-based throughout the tables. --generate replaces the requested SDF.
"""
import argparse
import csv
import re
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile

import numpy as np
from check_hanson_duplicate_history import JAR_SHA256, check, java, read_labels
from check_late_isotope_endocyclic_3d import coordinate_mol
from check_late_isotope_jmol import (
    JMOL,
    LAUNCHER,
    LAUNCHER_SHA256,
    SOURCES,
    atom_table,
    bond_table,
)
from check_late_isotope_transfer import (
    check_stock_comparisons,
    compare_carriers,
    encode,
    labels,
)
from rdkit import Chem, rdBase
from rdkit.Chem import AllChem
from rdkit.Chem.rdMolTransforms import GetDihedralDeg

# Name, random seed, methyl opposite the left arm, atom indices reversed, fluorinated arm.
CASES = (
    ('native-17', 17, True, False, None),
    ('native-73', 73, True, False, None),
    ('opposite-61', 61, False, False, None),
    ('reverse-indices', 17, True, True, None),
    ('fluoro-left', 17, True, False, 'L'),
    ('fluoro-right', 17, True, False, 'R'),
)


def arm(right):
    # Both A donors have two configured sites. Only the terminal hands differ on the right.
    a_second = '@@' if right else '@'
    a = f"[C@H:{11+right}]([C@H](F)[C@H](F)Cl)[C@H](F)[C{a_second}H](F)Cl"
    # The two B donors have opposite hands on the left and matching hands on the right.
    b_second = '@' if right else '@@'
    b = f"[C@H:{21+right}]([C@H](F)Cl)[C{b_second}H](F)Cl"
    return f"[C@H:{31+right}]({a}){b}"


def reference(opposite):
    slash = '/' if opposite else '\\'
    model = Chem.MolFromSmiles(f'C/[CH:50]=[C:51]({slash}{arm(0)}){arm(1)}')
    sites = {a.GetAtomMapNum(): a.GetIdx() for a in model.GetAtoms() if a.GetAtomMapNum()}
    for atom in model.GetAtoms():
        atom.SetAtomMapNum(0)
    sites[0] = 0   # methyl bonded to the CH terminal
    return Chem.AddHs(model), sites


def edit(model, sites, reverse, fluoro):
    if fluoro:
        root = model.GetAtomWithIdx(sites[31 if fluoro == 'L' else 32])
        h, = (n for n in root.GetNeighbors() if n.GetAtomicNum() == 1)
        if model.GetNumConformers():
            conf = model.GetConformer()
            c, xyz = conf.GetPositions()[[root.GetIdx(), h.GetIdx()]]
            conf.SetAtomPosition(h.GetIdx(), c + (xyz-c) * 1.36 / np.linalg.norm(xyz-c))
        h.SetAtomicNum(9)
        Chem.SanitizeMol(model)
    if reverse:
        size = model.GetNumAtoms()
        model = Chem.RenumberAtoms(model, list(reversed(range(size))))
        sites = {k: size - 1 - v for k, v in sites.items()}
    return model, sites


def generate(sdf):
    conformers = {}
    with sdf.open('w') as out:
        for name, seed, opposite, reverse, fluoro in CASES:
            key = (seed, opposite)
            if key not in conformers:
                mol, sites = reference(opposite)
                params = AllChem.ETKDGv3()
                params.randomSeed = seed
                params.useRandomCoords = True
                check(AllChem.EmbedMolecule(mol, params), 0)
                check(AllChem.MMFFOptimizeMolecule(mol, maxIters=1500), 0)
                conformers[key] = mol, sites
            mol, sites = conformers[key]
            mol, _ = edit(Chem.Mol(mol), sites, reverse, fluoro)
            Chem.RemoveStereochemistry(mol)
            mol.SetProp('_Name', name)
            lines = Chem.MolToMolBlock(mol).splitlines()
            start = 4 + mol.GetNumAtoms()
            for i in range(start, start + mol.GetNumBonds()):
                lines[i] = lines[i][:9] + '  0' + lines[i][12:]
            out.write('\n'.join(lines) + '\n$$$$\n')


def jmol_read(blocks, jar, sources, work):
    """Also check the reader loaded all H/C/F/Cl atoms, independently of stereo calls."""
    with ZipFile(sources) as archive:
        raw = archive.read(LAUNCHER)
    check(sha256(raw).hexdigest(), LAUNCHER_SHA256)
    launcher = work / LAUNCHER
    launcher.parent.mkdir(parents=True)
    launcher.write_bytes(raw)
    commands, expected_formulas, expected_sites = [], {}, set()
    for name, block in blocks.items():
        mol, _ = coordinate_mol(block)
        # Strip the title before every independent Jmol run.
        path = work / (name + '.mol')
        path.write_text('\n' + block.split('\n', 1)[1])
        elements = Counter(a.GetSymbol() for a in mol.GetAtoms())
        expected_formulas[name] = ' '.join(f'{symbol} {elements[symbol]}' for symbol in ('H', 'C', 'F', 'Cl'))
        commands += [f'load "{path}"', 'set cipRule6Full false', 'calculate chirality',
                     f'print "FORMULA {name} " + {{*}}.find("MF")']
        for i in range(mol.GetNumAtoms()):
            expected_sites.add((name, i))
            select = f'{{atomno={i+1}}}'
            commands.append(f'print "ATOM {name} {i} [" + {select}.chirality + "][" + {select}.cipRule + "]"')
    script = work / 'measure.spt'
    script.write_text('\n'.join([*commands, 'print "COMPLETE"', '']))
    log = java('-Djava.awt.headless=true', '-cp', jar, launcher, '-nos', script)
    lines = log.splitlines()
    check(lines.count('COMPLETE'), 1)
    check('script ERROR' in log, False)
    check(any(line.startswith('Jmol Version: 14.29.17 ') for line in lines), True)
    check([line for line in lines if line.startswith('FORMULA ')],
          [f'FORMULA {n} {f}' for n, f in expected_formulas.items()])
    result = {}
    for n, index, desc, rule in re.findall(r'^ATOM (\S+) (\d+) \[([^\]]*)\]\[([^\]]*)\]$', log, re.MULTILINE):
        key = (n, int(index))
        expected_sites.remove(key)
        result[key] = desc or '-', rule or '-'
    check(expected_sites, set())
    return result


def measure(sdf, centres, jmol, sources, table, prefixes):
    if not __debug__:
        raise ValueError("The signed comparison tracer requires assertions enabled")
    check(rdBase.rdkitVersion, '2025.09.6')
    for path, digest in ((centres, JAR_SHA256), (jmol, JMOL), (sources, SOURCES)):
        check(sha256(path.read_bytes()).hexdigest(), digest)
    raw = sdf.read_text().split('$$$$\n')
    check(raw.pop(), '')
    blocks = {b.split('\n', 1)[0]: b for b in raw}
    check(list(blocks), [case[0] for case in CASES])
    check(len(raw), len(CASES))
    stock = read_labels(centres, sdf, len(CASES))
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        observed = jmol_read(blocks, jmol, sources, work)
        # Repeat the stock reader independently on an untitled record.
        anonymous = work / 'untitled.sdf'
        anonymous.write_text('\n' + raw[0].split('\n', 1)[1] + '$$$$\n')
        check(read_labels(centres, anonymous, 1), {'null': stock[CASES[0][0]]})

    traces, rows, coordinates = [], [], {}
    for name, seed, opposite, reverse, fluoro in CASES:
        base, sites = reference(opposite)
        expected, sites = edit(base, sites, reverse, fluoro)
        mol, xyz = coordinate_mol(blocks[name])
        check(mol.GetRingInfo().NumRings(), 0)
        check({a.GetIsotope() for a in mol.GetAtoms()}, {0})
        check(atom_table(mol), atom_table(expected))
        # CTfile writes a double bond in either direction upon renumbering.
        def edges(model):
            return sorted((min(a,b), max(a,b), z) for a,b,z in bond_table(model))
        check(edges(mol), edges(expected))
        read = labels(mol)
        check(read, labels(expected))
        check(stock[name], encode(read))
        methyl, ch, fork, left, right = (sites[i] for i in (0,50,51,31,32))
        angle = abs(GetDihedralDeg(mol.GetConformer(), methyl, ch, fork, left))
        check(angle > 150 if opposite else angle < 30, True)
        actual = ('Z' if opposite else 'E') if fluoro != 'L' else ('E' if opposite else 'Z')
        aligned = ('E' if opposite else 'Z') if fluoro != 'R' else ('Z' if opposite else 'E')
        check((read[ch], read[fork]), (actual, actual))
        hyd, = (n.GetIdx() for n in mol.GetAtomWithIdx(ch).GetNeighbors() if n.GetAtomicNum()==1)
        sign = 1 if fluoro == 'L' else -1
        traces.append([((fork,left,right), actual, [sign] if fluoro else [0,0,0,0,sign]),
                       ((ch,methyl,hyd), actual, [1])])
        if not fluoro:
            check([read.get(sites[i]) for i in (21,11,22,12)], ['s',None,None,'R'])
            for i in (0,1):
                early = compare_carriers(mol, sites[31+i], (sites[21+i],sites[11+i]),
                                         zero_duplicate_mass=True)
                check((early.rule, early.sign, early.first.sphere), ('1a',1,3))
        roles = {ch:'CH-terminal', fork:'fork-terminal', left:'left-arm', right:'right-arm'}
        roles.update({sites[tag]: role for tag,role in ((21,'B-left'),(11,'A-left'),
                                                        (22,'B-right'),(12,'A-right'))})
        for atom in mol.GetAtoms():
            i = atom.GetIdx()
            desc, rule = observed[name,i]
            check(desc, aligned if i in (ch, fork) else read.get(i,'-'))
            if i in (ch, fork):
                check(rule, '4a' if i == fork and not fluoro else '1a')
            rows.append((name,i,atom.GetSymbol(),roles.get(i,'support'),
                         read.get(i,'-'),read.get(i,'-'),desc,rule))
        coordinates[name] = xyz
    original = coordinates[CASES[0][0]]
    check(coordinates['reverse-indices'], original[::-1])
    check(coordinates['native-73'] == original, False)
    for name in ('fluoro-left','fluoro-right'):
        check(sum(a != b for a,b in zip(original, coordinates[name],strict=True)), 1)
    check_stock_comparisons(sdf, centres, traces, prefixes)
    if table:
        with table.open('w', newline='') as handle:
            out = csv.writer(handle, delimiter='\t', lineterminator='\n')
            out.writerow(('record','atom_zero_based','element','role','rdkit','centres','jmol','jmol_rule'))
            out.writerows(rows)
    print(f'Checked {len(rows)} explicit-atom readings, {len(CASES)*2} signed stock prefixes and both geometries.')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for option in ('sdf','centres','jmol','sources'):
        cli.add_argument('--'+option, type=Path, required=True)
    cli.add_argument('--generate', action='store_true')
    cli.add_argument('--table', type=Path)
    cli.add_argument('--prefixes', type=Path)
    args = cli.parse_args()
    if args.generate:
        generate(args.sdf)
    measure(args.sdf.resolve(), args.centres.resolve(), args.jmol.resolve(), args.sources.resolve(),
            args.table, args.prefixes)
