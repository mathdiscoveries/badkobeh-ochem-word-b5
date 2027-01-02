# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic zero-float exact verifier and value emitter for badkobeh-ochem-word-b5. | Sections 4, 6, 7 | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

## Files that the paper promises

Files named in the paper or its accompanying notes:

- `searchlog.md`: a copy; how we work together is taken out of two sentences. SHA-256 of the original: `136ef147d55401f80a7af25251327074deb12a5885c6a75db4d2d6522ea14241`; of this copy: `3aca9e640fbd179d7f4854377b6cccebc6c423550a5bcd984348bc3e1f648395`.

These files belong to the edition 2026-12-30-v10 of the paper.

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `9419569621a16c7684dd170e9d11d518cdcf4feca1bcfd99f67b8923b92f75a5`; of this copy: `69060091821376cd5bc7c654f6b84ac38752c04199f07a52ebb36073bad11650`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. SHA-256 of the original: `0bcafde5bc4b064e653447c4e60af675ec2b057176fc30af0dc08daf4e996f86`; of this copy: `e1553267f5098a3420059092aaa1e44075f93c3f0bb846ebfc4653fae0a0cb87`.
- `compute.py`: the descriptions are those of the corrected paper; the code is the same. SHA-256 of the original: `f15e8ecf5ef83f8814b9b78361ffd190f9d90c13aa273ec7d81e813512d1600f`; of this copy: `25718b235cd7b0bf7339ddd5c85b2ac57fa04296c6d083a4b66cc2211c8e2311`.
