"""Reproduce physical bridge attachments from strict OPSIN CML and directional SMILES."""
import argparse
import hashlib
from pathlib import Path
import subprocess
from xml.etree import ElementTree as ET

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

C = '{http://www.xml-cml.org/schema}'


def bridge_relation(graph, atoms, trans):
    """Remove hubs and test whether the two designated refs occupy the same bridge."""
    left, x, y, right = atoms
    assert {left,y} <= graph[x] and {right,x} <= graph[y]
    components = []
    for start in graph[x] - {y}:
        chain = []
        previous, current = x, start
        while current != y:
            assert len(graph[current]) == 2 and current not in chain and current != x
            chain.append(current)
            next_atom, = graph[current] - {previous}
            previous, current = current, next_atom
        components.append(chain)
    assert sorted(map(len,components)) == [8,10]
    assert len(set(components[0]) | set(components[1])) == 18 and len(graph) == 20
    common = any(left in chain and right in chain for chain in components)
    return 'trans' if trans == common else 'cis', components


def cml_check(record):
    carbon = {a.get('id'): int(next(e.get('value') for e in a.findall(C+'label') if e.get('value').isdigit()))
              for a in record.findall(f'{C}atomArray/{C}atom') if a.get('elementType') == 'C'}
    graph = {loc: set() for loc in carbon.values()}
    for bond in record.findall(f'{C}bondArray/{C}bond'):
        i,j = bond.get('atomRefs2').split()
        if i in carbon and j in carbon:
            x,y = carbon[i],carbon[j]
            graph[x].add(y)
            graph[y].add(x)
            assert bond.get('order') == ('D' if {x,y} == {1,12} else 'S')
    stereo, = record.findall('.//'+C+'bondStereo')
    frame = [carbon[i] for i in stereo.get('atomRefs4').split()]
    assert set(frame[1:3]) == {1,12} and stereo.text in ('T','C')
    relation, components = bridge_relation(graph,frame,stereo.text=='T')
    return frame, components, relation


def main(args):
    folder = args.export
    folder.mkdir(parents=True,exist_ok=True)
    names = [f'(1{stereo})-bicyclo[10.8.0]{stem}-1(12)-ene'
             for stem in ('icos','eicos') for stereo in ('E','Z')]
    path = folder/'names.txt'
    path.write_text('\n'.join(names)+'\n')
    for ext in ('cml','smi'):
        result = subprocess.run(['java','-jar',str(args.opsin),'-o'+ext,str(path),str(folder/f'results.{ext}')],
                                check=True,capture_output=True,text=True)
        assert not result.stderr.strip(), result.stderr
    print('RDKit', rdBase.rdkitVersion, 'OPSIN SHA256', hashlib.sha256(args.opsin.read_bytes()).hexdigest())
    records = ET.parse(folder/'results.cml').getroot().findall(C+'molecule')
    print('name','OPSIN_CML_locant_frame','bridge_chains','bridge_relation','RDKit_focus_CIP','directional_SMILES','oxygen_control_CIP',sep='\t')
    for name,record,text in zip(names,records,(folder/'results.smi').read_text().splitlines(),strict=True):
        assert name == record.findtext(C+'name')
        frame,components,cml_relation = cml_check(record)
        mol = Chem.MolFromSmiles(text,sanitize=False)
        Chem.SanitizeMol(mol)
        Chem.SetBondStereoFromDirections(mol)
        bond, = [b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE]
        left,right = bond.GetStereoAtoms()
        x,y = bond.GetBeginAtomIdx(),bond.GetEndAtomIdx()
        graph = {a.GetIdx(): {b.GetIdx() for b in a.GetNeighbors()} for a in mol.GetAtoms()}
        assert bond.GetStereo() in (Chem.BondStereo.STEREOCIS,Chem.BondStereo.STEREOTRANS)
        relation, paths = bridge_relation(graph,[left,x,y,right],bond.GetStereo()==Chem.BondStereo.STEREOTRANS)
        assert cml_relation == relation == ('trans' if name.startswith('(1E)') else 'cis')
        # Falsification control: replace the two central CH2 groups in
        # the shorter bridge by O. The end exchange persists, but a fresh
        # Rule 1a distinction now occurs before reaching the other hub.
        shorter = min(paths, key=len)
        control = Chem.Mol(mol)
        for atom_id in shorter[3:5]:
            control.GetAtomWithIdx(atom_id).SetAtomicNum(8)
        Chem.SanitizeMol(control)
        rdCIPLabeler.AssignCIPLabels(control)
        control_letter = control.GetBondWithIdx(bond.GetIdx()).GetProp('_CIPCode')
        assert control_letter == ('E' if relation == 'trans' else 'Z')
        rdCIPLabeler.AssignCIPLabels(mol)
        if rdBase.rdkitVersion == '2025.09.6':
            assert bond.GetProp('_CIPCode') == ('Z' if relation == 'trans' else 'E')
        print(name,frame,components,relation,bond.GetProp('_CIPCode'),text,control_letter,sep='\t')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--opsin',required=True,type=Path)
    parser.add_argument('--export',required=True,type=Path)
    main(parser.parse_args())
