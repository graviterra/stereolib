"""Typeset the research note. Requires ReportLab 4.4, Lato and DejaVu Sans."""

import json
from pathlib import Path
from xml.sax.saxutils import escape

from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

ROOT = Path(__file__).resolve().parent
DATA = json.loads((ROOT / "report.json").read_text())
for key, subpath in [
    ("Body", "lato/Lato-Regular"),
    ("Bold", "lato/Lato-Bold"),
    ("Heavy", "lato/Lato-Heavy"),
    ("Math", "dejavu/DejaVuSans"),
]:
    pdfmetrics.registerFont(
        TTFont(key, "/usr/share/fonts/truetype/" + subpath + ".ttf")
    )
pdfmetrics.registerFontFamily("Body", normal="Body", bold="Bold")
C = Canvas(str(ROOT / "one-decoder.pdf"), pagesize=(612, 792), invariant=1)
C.setTitle("One binary decoder, every rank gap")
C.setAuthor("TetraStereo | Research working note")
navy = "#113043"
teal = "#006C64"
ink = "#1C3845"
gray = "#44606D"
light = "#E8F5F2"
rule = "#C8DAD8"
orange = "#B24D20"
L = 46
W = 520
y = 0


def text(x, top, s, size=11, f="Body", color=navy, align="left"):
    C.setFont(f, size)
    C.setFillColor(HexColor(color))
    if not all(ord(a) in pdfmetrics.getFont(f).face.charToGlyph for a in s):
        raise ValueError((s, f))
    {"left": C.drawString, "center": C.drawCentredString, "right": C.drawRightString}[
        align
    ](x, 792 - top, s)


def line(x, y0, x1, y1, col=rule, width=0.7):
    C.setStrokeColor(HexColor(col))
    C.setLineWidth(width)
    C.line(x, 792 - y0, x1, 792 - y1)


def box(x, top, w, h, col):
    C.setFillColor(HexColor(col))
    C.roundRect(x, 792 - top - h, w, h, 7, stroke=0, fill=1)


def paragraph(s, size=11.4, after=9, left=L, width=W, color=ink):
    global y
    if s.count("**") % 2:
        raise ValueError(s)
    parts = escape(s).split("**")
    buf = ""
    for i, part in enumerate(parts):
        cur = "Bold" if i % 2 else "Body"
        piece = ""
        for a in part:
            if ord(a) in pdfmetrics.getFont(cur).face.charToGlyph:
                piece += a
            else:
                if ord(a) not in pdfmetrics.getFont("Math").face.charToGlyph:
                    raise ValueError(a)
                piece += '<font name="Math">' + a + "</font>"
        buf += ("<b>" + piece + "</b>") if i % 2 else piece
    p = Paragraph(
        buf,
        ParagraphStyle(
            "main",
            fontName="Body",
            fontSize=size,
            leading=1.37 * size,
            textColor=HexColor(color),
            allowWidows=False,
        ),
    )
    _, h = p.wrap(width, 740)
    p.drawOn(C, left, 792 - y - h)
    y += h + after


def title(n, topic, main, sub):
    global y
    text(L, 38, "TETRASTEREO     /     SIGN SYSTEMS", 9, "Heavy", teal)
    text(566, 38, topic.upper(), 9, "Bold", gray, "right")
    line(L, 49, 566, 49)
    text(L, 86, main, 25, "Heavy")
    if pdfmetrics.stringWidth(main, "Heavy", 25) > W:
        raise ValueError(main)
    text(L, 107, sub, 12.2, "Bold", teal)
    if pdfmetrics.stringWidth(sub, "Bold", 12.2) > W:
        raise ValueError(sub)
    line(L, 747, 566, 747)
    text(L, 765, "WORKING NOTE     /     14 DECEMBER 2026", 8.6, "Bold", gray)
    text(566, 765, f"{n:02d}    /    05", 9, "Bold", gray, "right")
    y = 127


def head(s):
    global y
    y += 14
    text(L, y, s, 13.6, "Heavy", navy)
    y += 7


def equation(s):
    global y
    if pdfmetrics.stringWidth(s, "Math", 12) > W - 8:
        raise ValueError(s)
    box(L, y, W, 32, light)
    text(306, y + 21, s, 12, "Math", teal, "center")
    y += 43


def end(n):
    if y > 739:
        raise ValueError((n, y))
    print("Page", n, "bottom", round(y))
    C.showPage()


def table(headers, rows, starts):
    global y
    box(L, y, W, 23, navy)
    for x, s in zip(starts, headers, strict=True):
        text(x, y + 15, s, 9.3, "Bold", "#FFFFFF")
    y += 23
    for i, row in enumerate(rows):
        if i % 2:
            box(L, y, W, 22, "#F0F6F6")
        for j, (x, s) in enumerate(zip(starts, row, strict=True)):
            text(
                x,
                y + 15,
                s,
                10.3,
                "Bold" if j == 0 else "Body",
                teal if j == 0 else ink,
            )
        y += 22
    y += 10


def draw_perm(x, top, pi, lab, outcome):
    box(x, top, 253, 134, light)
    text(x + 13, top + 19, lab, 10.4, "Heavy", teal)
    for i, j in enumerate(pi):
        line(
            x + 31 + i * 47,
            top + 45,
            x + 31 + j * 47,
            top + 90,
            orange if j < i else teal,
            1.9,
        )
    for i in range(5):
        for level in (45, 90):
            px = x + 31 + i * 47
            C.setFillColor(HexColor(navy))
            C.circle(px, 792 - top - level, 9, fill=1, stroke=0)
            text(px, top + level + 3, chr(65 + i), 8.6, "Heavy", "#FFFFFF", "center")
    text(x + 126.5, top + 121, outcome, 11.6, "Heavy", navy, "center")


title(
    1,
    "Result",
    "One binary decoder, every rank gap",
    "Reassigning two edge endpoints can double the number of lattice classes.",
)
paragraph(
    "Suppose every allowed reading selects the same labelled vertex in two systems. How different can their arithmetic be? At 64 vertices on each side, one system has **two lattice classes** and another has **33,554,432**. Every power of two between them occurs. Both the number of edges and the degree of each vertex stay fixed.",
    12.1,
    13,
)
draw_perm(
    L,
    y,
    (0, 1, 2, 3, 4),
    "A   /   Each edge returns to its own block",
    "5 cycles     /     32 classes",
)
draw_perm(
    L + 267,
    y,
    (1, 2, 3, 4, 0),
    "B   /   The five blocks form one cycle",
    "1 cycle     /     2 classes",
)
y += 143
paragraph(
    "Example with 16 vertices per side and 29 edges. Each letter represents one block. Follow a line down, return to the same letter at the top, then repeat. The five lines are the only edges whose endpoints may move. All have label zero, so every sum of decoder labels stays unchanged.",
    10.3,
    10,
    color=gray,
)
paragraph(
    "Two integer points in the sign span belong to the same class if steps made from half-differences of sign rows can connect them. Counting these classes measures what those steps fail to reach.",
    11.4,
    9,
)
head("The cycle rule")
paragraph(
    "Let h = 2ʳ ≥ 4 and let D = ⌊(2h − 3)/5⌋. There are D adjustable edges among 2h − 3. For any permutation π of their right endpoints, count its cycles c(π), including fixed points. The family constructed below obeys this identity."
)
equation("rank over ℝ − rank over 𝔽₂   =   c(π)   =   log₂ |L / Γ|")
paragraph(
    "Each cycle carries one independent binary choice of lattice class. A swap joins two cycles or splits one, so it halves or doubles the number of classes. The decoder reads the same syndrome and selects the same vertex for every input. Individual signs on moved edges can change."
)
head("Two different size questions")
paragraph(
    "With h = 64, **101 edges force gap 25** under the stated hypotheses. To see every gap at one common size, **125 edges are necessary and sufficient**. Both statements follow from the same counting bound."
)
paragraph(
    "This is a result about a real sign factor and a binary complement. The complement is only a list of patterns. Realizing a suitable opposite factor by equations remains open.",
    10.8,
    0,
    color=teal,
)
end(1)

title(
    2,
    "Definitions and input theorem",
    "What the missing classes measure",
    "The graph counts components. The sign equations select a single exceptional vertex.",
)
paragraph(
    "Use a simple bipartite indexing graph with h vertices in each part, no isolated vertices and an odd number e of edges. For each component record its two part sizes (a, b). A selection of components belongs to K if its two totals are even. Require that **no selection in K has total two in either part**. Write C for the component count and k for the binary rank of the columns (a mod 2, b mod 2)."
)
head("Sign equations")
paragraph(
    "Take one internal pair u, v and one exposed pair p, q per edge. All are signs. Introduce real parameters z on the left and w on the right. On edge ij set p = zᵢ + wⱼ and q = zᵢ − wⱼ. The two sums are prescribed by"
)
equation("Σ zᵢ = (h − 2)(u + v)/2                 Σ wⱼ = (h − 2)(u − v)/2")
paragraph(
    "Exactly one endpoint on each edge has value ±1. The other is zero. Thus each component activates one part. Both active totals are even. Pin u = 1. When v = 1 the left sum is h − 2, so at most two left vertices can be inactive. The restriction on K excludes two. All left vertices are active with one negative exception. For v = −1 the right part plays that role. Reversal gives all remaining sign rows."
)
head("The lattice behind the count")
paragraph(
    "Let L be the integer points in the real span of the sign rows. Let Γ be the lattice generated by all half-differences of rows. Binary rank means the dimension of Γ reduced modulo two. The sign-factor theorem in [1, §10] identifies all three quantities."
)
equation(
    "L / Γ ≅ K                     real rank = 2h                     gap = dim K = C − k"
)
paragraph(
    "For the rank calculation each layer has parameter matrix J − 2I, where J has all entries one. It is invertible for h > 2. A binary affine relation among the pinned rows selects an even number from each layer. Every p column forces equal membership at its two endpoints, and then all q columns agree. These relations are exactly K. Reversal adds one binary dimension."
)
paragraph(
    "For the quotient, parameters of an integer point are integers or half-integers with the same fractional bit on a component. Those bits form ε in K by the sum equations. The class is ε + (u + v)1 modulo two. Arbitrary bits are possible by integer adjustments on both sides. Integral zero-sum parameter changes are generated by differences within layers. The two pinned rows, one per layer, and their half-difference account for the remaining kernel [1, §10].",
    10.9,
    8,
)
paragraph(
    "Each edge contributes p + q = 2zᵢ to the coordinate sum. Its parity is the fractional bit of that component. Including u and v, the total parity is the dot product of the class with the component edge counts, since e is odd. The full selection gives odd parity. Thus exactly half the classes have odd sum.",
    10.9,
    9,
)
paragraph(
    "The covariance graph on sign coordinates is connected even when the indexing graph splits. These are two distinct graphs.",
    10.4,
    0,
    color=teal,
)
end(2)

title(
    3,
    "Construction",
    "One decoder for all the permutations",
    "Start with the component sizes and vertex labels of the extremal construction in [1, §11].",
)
paragraph(
    "Identify the h labels on each side with all r-bit words, using XOR for addition. A block is a set of left vertices and a set of right vertices with equal label XOR. The construction supplies D + 2 disjoint blocks covering both sides. We use the following three features.",
    11.4,
    9,
)
paragraph(
    "**One block** consists of the two vertices labelled zero. **Two reserved blocks** have independent parity columns (1, 0) and (0, 1). **Each remaining block** has at least two vertices on each side. The restriction on K holds for this partition."
)
head("Obtaining the blocks")
paragraph(
    "Write r = 4j + d with d in {0, 2, 3, 5}. Here are the bases from [1]. A five-set of distinct labels of XOR zero supplies two blocks by splitting it into a pair and a triple and then exchanging the two parts."
)
table(
    ["d", "Blocks in the last d dimensions", "Count"],
    [
        ("0", "The zero block alone.", "1"),
        ("2", "Add {3} opposite {1, 2} and the reverse to the zero block.", "3"),
        ("3", "Use the d = 2 base and add {4, 5, 6, 7} on both sides.", "4"),
        (
            "5",
            "Use d = 2, add {4, 8, 12} on both sides, then five groups of five.",
            "14",
        ),
    ],
    [58, 95, 515],
)
paragraph(
    "For d = 5 the five-sets are (5,6,7,9,13), (10,16,17,18,25), (11,19,20,22,26), (14,21,24,28,31) and (15,23,27,29,30). For the other 4j dimensions take j copies of the even five-bit space. Simultaneous rotation has orbits of size five on nonzero vectors, each with XOR zero. For each orbit and each final label c, append c, Ac, c + Ac, c, c to its five members. Take A and I + A invertible, e.g. multiplication by a field element other than zero or one for d > 0. For d = 0 all appended labels vanish. This partitions all remaining labels.",
    10.9,
    9,
)
paragraph(
    "The block count is the base count plus 2(h − 2ᵈ)/5. Reserve the two unequal stars if d > 0, or two transposed five-set blocks if d = 0. A size two has odd opposite size, and two singleton parts on the same side have opposite parities across them. This proves the restriction on K.",
    10.9,
    9,
)
head("Assigning the edges")
paragraph(
    "Give each block a spanning tree. Label its edges so the XOR at each vertex equals its vertex label. Remove leaves successively, assigning their required XOR and updating the neighbour. Equal block XORs ensure the final equation. Mark the edge of the zero block, whose label is zero. In each unreserved larger block, add and mark one missing edge of label zero. One exists because both part sizes are at least two. The edge count is"
)
equation("2h − (D + 2)  tree edges   +   (D − 1)  added edges   =   2h − 3.")
end(3)

title(
    4,
    "Proof",
    "Why one cycle gives one binary choice",
    "Permuting right endpoints keeps every degree fixed and preserves each labelled vertex sum.",
)
head("The graph after a permutation")
paragraph(
    "Permute the right endpoints of the D marked edges by π. No repeated edge can occur. An unchanged edge was legal at the start, and an edge between different blocks is new. Marked left endpoints are all distinct. Every larger block stays connected by its spanning tree. The zero block has two vertices and no unmarked edge. If its edge moves, the rest of its permutation cycle supplies a path from one zero vertex to the other."
)
paragraph(
    "Thus the original blocks merge exactly along the cycles of π. The two reserved blocks remain separate. A union of new components is a union of original blocks, so the restriction on K still holds. There are c(π) + 2 components, and the two reserved parity columns retain rank two."
)
head("The entire quotient")
paragraph(
    "Choose a bit for each cycle. The two even-total equations now determine the bits on the reserved components uniquely. Conversely any valid selection is constant on each cycle. Restriction to the D marked blocks identifies the quotient, linearly, with the fixed vectors of the permutation."
)
equation("L / Γ  ≅  Fix(π)  =  {x ∈ 𝔽₂ᴰ  |  πx = x}")
paragraph(
    "A transposition acting on the right endpoints merges two cycles if they were separate and splits one otherwise. To obtain a gap g between 1 and D, use one cycle of length D − g + 1 and fix the remaining g − 1 positions. The two extremes are exactly D − 1 swaps apart. A D-cycle is a product of D − 1 swaps and no swap changes the count by more than one.",
    11.4,
    9,
)
head("Why every input keeps the same decoder output")
paragraph(
    "Write negative signs as bits. For a port mask x, form F(x) by taking the XOR of edge labels at its negative p positions. This function ignores q. The XOR of all labels on one side is zero, so F is invariant under reversing all signs. At either pinned reading, negative p positions are precisely the edges incident to the exceptional vertex. F returns its label. Every label occurs exactly once."
)
paragraph(
    "Use as complement all even port masks b with F(b) = 0. For any target crossing word of the prescribed parity, its syndrome specifies the exceptional vertex. The pinned port row a is thereby fixed, and b is the target XOR a. It is even with zero syndrome. Reversing both rows gives the only other lift. The same complement and the same label selection work for every permutation, since the marked edges all have label zero."
)
paragraph(
    "The row a and the compensating mask b may change. Each port pair contributes one disagreement when v = −1 and none when v = 1. Since e is odd, requiring the correct crossing parity gives precisely the even words once the internal reading is included.",
    10.7,
    0,
    color=teal,
)
end(4)

title(
    5,
    "Sharp bounds and checks",
    "How many edges are necessary?",
    "Within the bipartite family the minimum cost of each gap is exact.",
)
paragraph(
    "Any graph with 2h vertices and C components needs at least 2h − C edges. Since C = g + k with k ≤ 2, a gap g requires e ≥ 2h − g − 2. The family also requires e odd. The sharp upper bound g ≤ D is [1, §11]. In particular gap one requires at least 2h − 3 edges."
)
head("Every gap at each admissible size up to 2h − 3")
paragraph(
    "Take any odd e with 2h − D − 2 ≤ e ≤ 2h − 3. Retain m = e − (2h − D − 3) marked edges, always including the zero block edge. Omit the other added edges. Permute only the retained endpoints. The D − m blocks with omitted edges stay connected and each supplies a free bit. The same proof gives"
)
equation("g = D − m + c(π)                   2h − e − 2 ≤ g ≤ D")
paragraph(
    "Every integer in the interval occurs with the same degrees and decoder at that size. The smallest odd integer at least 2h − g − 2 therefore suffices for each g. At h = 64 the 101-edge construction in [1] has no room for a smaller gap.",
    11.2,
    9,
)
table(
    ["Edges at h = 64", "Movable edges", "Possible gaps", "Possible class counts"],
    [
        ("101", "1", "25 only", "33,554,432 only"),
        ("103", "3", "23 to 25", "2²³, 2²⁴, 2²⁵"),
        ("113", "13", "13 to 25", "Powers of two from 2¹³ to 2²⁵"),
        ("125", "25", "1 to 25", "Powers of two from 2 to 2²⁵"),
    ],
    [57, 162, 266, 365],
)
head("Independent integer calculation")
full = sum(d["full_width_smith_forms"] for d in DATA)
small = sum(len(w["gaps"]) for d in DATA for w in d["smaller_widths"])
paragraph(
    "For a pinned row s, use s and (t − s)/2 for every other pinned row t as integer generators. They generate Γ since opposite rows are present. Smith normal form gives the cyclic factors in the saturation L. The replay found only ones and twos. At 101 edges it found **103 ones and 25 twos**. At 125 edges a single cycle instead gives **127 ones and one two**.",
    11.1,
    8,
)
paragraph(
    f"At full width the replay checked {full:,} permutations. It exhausted h = 4, 8, 16 and used one representative of every cycle type at h = 32 and 64 (77 and 1,958 types). It checked {small} additional cases at smaller widths. The proof supplies the other permutations. The extension is a written argument with computational checks. The seven Lean checks in [1] concern additive coverage only.",
    10.8,
    9,
)
paragraph(
    "**A counting consequence.** At full width, a uniformly random permutation gives exactly D + 1 classes on average, or 26 at h = 64. Each subset of size t is fixed by t!(D − t)! permutations. Across all subsets of that size this gives D! fixed pairs. Sum over t = 0 to D and divide by D!.",
    10.7,
    8,
    color=teal,
)
paragraph(
    "**[1]** TetraStereo, Missing lattice classes in ring sign systems, 14 December 2026, §§10-13. The original extremal construction and quotient argument are credited there to Astra. The present note derives the permutation construction and the sharp edge costs. Historical priority and chemical realizability remain open.",
    9.9,
    0,
    color=gray,
)
end(5)
C.save()
