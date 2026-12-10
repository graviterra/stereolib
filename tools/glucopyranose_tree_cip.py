"""Read ordinary R/S at C1–C5 of O-linked aldohexopyranose networks.

One rooted, closed-ring α-D-glucopyranose reference molecule per site.
Children are glycosyl donors; slots 2, 3, 4 and 6 name parent hydroxyls.
A sitewise inversion mask (C1 through C5) also supports epimers and β forms.
Optional C2 acetamido replaces OH with NHCOCH3. No other modifications,
isotope labels, open-chain ends, charge or non-O glycosidic links.
"""

from operator import index


def descriptors(links, inversions=(), n_acetyl=()):
    """Return C1..C5 words in topological numbering, reducing residue first.

    links[i-1]=(parent, slot) describes residue i. inversions is a collection
    of (zero-based residue, carbon locant) relative to α-D-glucopyranose.
    """
    edges = [(i, index(p), index(s)) for i, (p, s) in enumerate(links, 1)]
    if any(not 0 <= p < i for i, p, _ in edges):
        raise ValueError("tree parent must precede child")
    return network_descriptors(len(edges) + 1, edges, inversions, n_acetyl)


def network_descriptors(n, edges, inversions=(), n_acetyl=()):
    """Return C1..C5 words for a tree or an intermolecular-linkage cycle.

    Each (i,p,s) is i:C1 -> p:Os between distinct residues. Each donor
    and acceptor slot is used at most once. Disconnected inputs are read
    componentwise. No C1--O--C1 link or intramonomer anhydro bridge.
    """
    n = index(n)
    if n < 1:
        raise ValueError("a residue is required")
    acetyl = {index(i) for i in n_acetyl}
    if any(not 0 <= i < n for i in acetyl):
        raise ValueError("invalid 2-acetamido residue")
    accept = [set() for _ in range(n)]
    donor = [(None, None)] * n
    for child, parent, slot in edges:
        child, parent, slot = index(child), index(parent), index(slot)
        if (
            not 0 <= parent < n
            or not 0 <= child < n
            or parent == child
            or donor[child][0] is not None
            or slot not in (2, 3, 4, 6)
            or (parent in acetyl and slot == 2)
            or slot in accept[parent]
        ):
            raise ValueError("invalid parent, hydroxyl locant or repeated acceptor")
        accept[parent].add(slot)
        donor[child] = (parent, slot)
    flips = {(index(i), index(j)) for i, j in inversions}
    if any(not 0 <= i < n or not 1 <= j <= 5 for i, j in flips):
        raise ValueError("invalid epimer position")
    result = []
    for i, ((parent, slot), acc) in enumerate(zip(donor, accept)):
        parent_is_acetyl = parent in acetyl
        word = [
            "R" if slot in (2, 3, 4) and not (slot == 3 and parent_is_acetyl) else "S",
            "R",
            "R" if i in acetyl or (4 in acc and 2 not in acc) else "S",
            "R" if i not in acetyl and 3 in acc else "S",
            "R",
        ]
        for j in range(1, 6):
            if (i, j) in flips:
                word[j - 1] = {"R": "S", "S": "R"}[word[j - 1]]
        result.append("".join(word))
    return result
