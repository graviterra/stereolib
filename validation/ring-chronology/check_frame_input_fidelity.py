"""Check fidelity of localized charges, coordination bonds and atom annotations."""
import sys
from pathlib import Path

from rdkit import rdBase

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from stereo_frame_key import molecular_key
from stereo_frame_smiles import representative_from_key


def main() -> None:
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for text, reason in (
        ("CN(=O)=[18O]", "changes atom charges"),
        ("CN(=[18O])=O", "changes atom charges"),
        ("[NH3]-[Cu+2]", "changes a coordination bond"),
        ("[65536CH4]", "numeric atom annotation"),
        ("[65537CH4]", "numeric atom annotation"),
        ("[NaH256]", "numeric atom annotation"),
        ("F[C@TH1H256](Cl)Br", "numeric atom annotation"),
        ("[256C+256]", "numeric atom annotation"),
        ("[Na-129]", "numeric atom annotation"),
        ("C=1CCCCC-1", "conflicting ring-closure bond"),
        ("C-1CCCCC=1", "conflicting ring-closure bond"),
        ("C=1CCCCC#1", "conflicting ring-closure bond"),
        ("C=1CCCCC1C-1CCCCC=1", "conflicting ring-closure bond"),
        ("C=%10CCCCC-%10", "conflicting ring-closure bond"),
        ("C=%(123)CCCCC-%(123)", "conflicting ring-closure bond"),
        (r"C/1=C/CCCCCC/1", "conflicting ring-closure bond"),
        ("N->1CC[Cu]->1", "conflicting ring-closure bond"),
    ):
        try:
            molecular_key(text)
        except ValueError as exc:
            assert reason in str(exc), (text, str(exc))
        else:
            raise AssertionError(f"accepted input that loses information: {text}")

    # These two localized nitro records explicitly fix different isotope
    # environments. Reordering either one's branches must preserve its key.
    localized = ("C[N+]([O-])=[18O]", "C[N+](=O)[18O-]")
    assert molecular_key(localized[0]) != molecular_key(localized[1])
    for text, alternate in (
        (localized[0], "C[N+](=[18O])[O-]"),
        (localized[1], "C[N+]([18O-])=O"),
        ("[NH3]->[Cu+2]", "[Cu+2]<-[NH3]"),
        ("[13cH]1ccccc1", "[13CH]1=CC=CC=C1"),
        ("F[C@TH1H](Cl)Br", "F[C@H](Cl)Br"),
        ("C=1CCCCC=1C-1CCCCC-1", "C1CCCCC=1C1CCCCC1"),
        ("C=%10CCCCC%10", "C%(123)CCCCC=%(123)"),
        ("N->1CC[Cu]<-1", "[Cu]<-1CCN->1"),
        (r"C/1=C/CCCCCC\1", r"C1=C/CCCCCC\1"),
        (r"C-1=C/CCCCCC\1", r"C/1=C/CCCCCC-1"),
    ):
        key = molecular_key(text)
        assert molecular_key(alternate) == key
        assert molecular_key(representative_from_key(key)) == key
    print(f"RDKit {rdBase.rdkitVersion}: cleanup, overflow and conflicting ring bonds rejected; "
          "localized, aromatic and compatible ring-closure records round-trip.")


if __name__ == "__main__":
    main()
