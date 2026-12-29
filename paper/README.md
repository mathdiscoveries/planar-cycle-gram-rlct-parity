# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact and numerical illustrations for planar-cycle-gram-rlct-parity. | Sections 7, 9 | 11 s |
| `paper/figures/make_hero_parity.py` | Generate hero_parity.png (parity dichotomy of (lambda_n, m_n) + Z_n(t) ratios). | not named in the text | 6 s |
| `paper/figures/make_mechanism_geometry.py` | Generate mechanism_geometry.png (closing phase f(a) and odd section polytope P_1). | not named in the text | 1 s |
| `paper/figures/make_proof_architecture.py` | Generate proof_architecture.png (proof flow and all 11 Lean compared theorems). | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.15.
The Python import scan found matplotlib.

## Files that the paper promises

Files named in the paper or its accompanying notes:

- `evidence/litsearch.md`: a copy; the names of our working sessions and of a search program are taken out; the record files that it names are not here. SHA-256 of the original: `23a9de31dcc3f1bb5a05fe063334abf7a7401ea4c188b62708254e0d732622c6`; of this copy: `3afb1a84579ffe8e085731614c2a87454ceda27ea7cd33e4cf309bbaf4857491`.

These files belong to the edition 2026-12-21-v3 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `b3f2ef6005d359edfa4c168383311dd9faaa2189a5337d30d597135a125f62aa`; of this copy: `8a0a40df92657f116e4d52829ab0db5fef00dd0c6f363b7621080d5654cabb38`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
