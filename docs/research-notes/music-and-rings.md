# Two chords that tell rings apart

Play C, C♯, E, F♯. Then play C, C♯, E♭, G. The two chords sound different. Can a list of all six pairwise intervals tell you which chord you heard?

Place the twelve pitch classes on a clock, starting with C at zero. Measure the shorter distance between each pair of notes. Each chord contains every distance from one to six exactly once. Even if you slide the first pattern around the clock or read it backwards, it never lands on the second. These are the all-interval tetrachords [4-Z15 and 4-Z29 in the Forte catalogue](https://musictheory.pugetsound.edu/mt21c/ListsOfSetClasses.html). The Z in those names is a music-theory convention, unrelated to an alkene descriptor.

[Listen and try the tests](https://www.graviterra.org/stereolib#sl-music) · [Ring study](fiber-note.pdf) · [Detailed argument, recorded audio and data](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/shape-fiber.zip)

**The source of ambiguity at one scale becomes the instrument of resolution at another.**

## Listen to all four examples

[Complete recording, 20 seconds, WAV](https://raw.githubusercontent.com/graviterra/stereolib/main/assets/intervals.wav) · [Interactive score](https://www.graviterra.org/stereolib#sl-music)

| Time | What you hear |
| --- | --- |
| 0–4 s | Chord A, C C♯ E F♯, first note by note and then together |
| 4–8 s | Chord B, C C♯ E♭ G, played the same way |
| 8–14 s | Pattern 1, two six-note layers interleaved on a 24-step octave |
| 14–20 s | Pattern 2, the same layers with one shifted by four semitones |

The fixed layer is C, E, F, G, A♭, A. The moving layer is C, D, E, F, G, A raised by a quarter tone. The two patterns share eight of their twelve pitches. All 253 counts for triples agree, counting the starts where marks occur at offsets 0, *i* and *j* for each 1 ≤ *i* < *j* ≤ 23. This is pair 4 in the table below.

## Turn the ambiguous shapes into measuring tools

Imagine a ring of 24 sites. Each site is marked or empty. Count every pattern of up to three marked positions as you go clockwise around the ring. Even with those counts, six pairs of patterns remain indistinguishable after rotations and reversals are factored out.

Now lay a four-hole stencil on the ring. For the first chord, punch holes at positions 0, 1, 4 and 6. For the second, use 0, 1, 3 and 7. Slide each stencil around the ring and count placements with all four holes marked, adding the counts in both directions. Keep the same integer offsets on the larger circle. Each step now spans half as much of a turn.

For the two patterns in the recording, number the 24 positions clockwise from zero. A fits twice in each. B fits just once in pattern 1, clockwise from 8. In pattern 2 it fits clockwise from 16 and counterclockwise from 17. We are comparing positions on a circle. The four pitches need not sound simultaneously.

| Absolute difference in counts | Pair 1 | Pair 2 | Pair 3 | Pair 4 | Pair 5 | Pair 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0, 1, 4, 6 | 1 | 1 | 1 | 0 | 1 | 0 |
| 0, 1, 3, 7 | 0 | 1 | 0 | 1 | 1 | 1 |

Every column has a 1. Together the two counts resolve every pair. The [enumeration](../../validation/ring-chronology/check_ring_music.py) checks 699,252 patterns up to rotation and every one of the 256 possible four-position stencils up to rotation and reversal. No single stencil separates more than four of the six pairs. If clockwise and counterclockwise counts are combined from the start, 68 pairs remain and the minimum rises to four stencils.

In the study's symmetric carbon rings, the distances between methyl carbons can encode these gaps. One pair even shares all indexed R/S letters and the same triangle counts. Four-carbon shapes tell the two apart. The reconstruction result concerns an individual binary pattern up to rotation and reversal. It does not determine absolute handedness or establish experimental resolution.

## Three notes and a double-bond rule

Keep the first three positions of the first chord, C, C♯ and E. Give each note a choice of two octaves. Read Z whenever a pair stays in the same octave and E whenever it changes. Going around the triangle, the number of changes must be even. The four possibilities are ZZZ, ZEE, EZE and EEZ. [One projected triene and four saturated carriers](projected-rings.md#three-notes-and-four-arrangements) realize that same relation in different ways.

## Choosing which measurements to make

Can a measurement identify the right answer within a family and still fail to tell us whether we chose the right family? [Three methylenes and the stereochemistry of a whole ring](mix-note.pdf) gives a concrete example.

A [separate finite experiment](../../validation/ring-chronology/check_mixed_musical_switch.py) uses two patterns on 24 positions built by interleaving six-note sets. One layer starts from C, D, E, F, G, A. In the other, D moves to A♭. Shift the first layer by a major third to form the second pattern. The experiment uses a reflected registration of that pattern.

Each family has 24 rotations. Encode the signs at the 24 positions as R/S. Choose five pairs of positions and record Z for matching signs and E for opposite signs. For one choice of five pairs, even adding the letter at any one specified position gives identical frequencies in the two families. A different choice of five pairs identifies all 24 mirror pairs. Adding any one specified R/S letter distinguishes all 48 readings.

The [four tables and coordinates](../papers/data/mixed-projection/switch/music) use the same 1,313-carbon graph. Only three projected carbon positions change. The five pair relations are imposed in this construction. They are not a general law relating R/S to E/Z. An [independent rank calculation](../../validation/ring-chronology/check_mixed_tetrachord_reports.py) tests measurements on the 29 four-note classes with rotations, reversals and mirror signs averaged.

In the mixture model, measurements of pairs of sites already constrain the possible proportions. The note proves that seven extra binary readings suffice to identify every mixture of the 29 classes, and six cannot suffice. If each extra reading must compare just two signs, nine are necessary and sufficient. These bounds assume the averaging and measurement rules stated in the note.

## Reproduce the counts

Run from the repository root with Python assertions enabled. The first three scripts use the standard library. The [coordinate replay](projected-rings.md#reading-the-labels-from-three-dimensional-coordinates) covers all four tables, including 96 structures on the 1,313-carbon graph.

```sh
v=validation/ring-chronology
m=docs/papers/data/mixed-projection/switch/music
python3 -B "$v/check_ring_music.py"
python3 -B "$v/check_mixed_musical_switch.py" | cmp - "$m/music.txt"
python3 -B "$v/check_mixed_tetrachord_reports.py" | cmp - "$m/mixtures.txt"
```
