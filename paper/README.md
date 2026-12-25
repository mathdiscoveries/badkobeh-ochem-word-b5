# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic zero-float exact verifier and value emitter for badkobeh-ochem-word-b5. | Sections 4, 6, 7 | 3 s |
| `paper/figures/make_complexity_and_rote.py` | Generate Figure 2: Four-Tier Complexity Hierarchy and Pullback Cuts. | not named in the text | 19 s |
| `paper/figures/make_hero.py` | Generate 1:1 print-scale 300-DPI Page-1 Hero Graphic for Badkobeh--Ochem b_5 draft3. | not named in the text | 3 s |
| `paper/figures/make_interval_exchange.py` | Generate Figure 2: 5-Interval Coding, 3-IET T, Involution S, and Orbit. | not named in the text | 5 s |
| `paper/figures/make_sharp_critical_exponent.py` | Generate Figure 3: Sharp 2nd-Order Critical Exponent & Fibonacci Decay. | not named in the text | 62 s |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

## Files that the paper promises

"the preprint, verification archive (compute.py, Lean sources, bibliography ledger)"

- `references-checked.md`: a copy; the name of a working file and the kind of a search limit are reworded. SHA-256 of the original: `e47dc9e80a57df14d2772424cbdbb65424d2ae03622658fe975ad08dd3c700b6`; of this copy: `e105518e09cbf559ac4fa28f26875dacf991ff1f118a4e49feabf779b2ece5f0`.

"prior-work search logs"

- `searchlog.md`: a copy; how we work together is taken out of two sentences. SHA-256 of the original: `136ef147d55401f80a7af25251327074deb12a5885c6a75db4d2d6522ea14241`; of this copy: `3aca9e640fbd179d7f4854377b6cccebc6c423550a5bcd984348bc3e1f648395`.

These files belong to the edition 2026-12-21-v6 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `9419569621a16c7684dd170e9d11d518cdcf4feca1bcfd99f67b8923b92f75a5`; of this copy: `69060091821376cd5bc7c654f6b84ac38752c04199f07a52ebb36073bad11650`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `0bcafde5bc4b064e653447c4e60af675ec2b057176fc30af0dc08daf4e996f86`; of this copy: `e1553267f5098a3420059092aaa1e44075f93c3f0bb846ebfc4653fae0a0cb87`.
