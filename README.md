# The exact error exponent in deterministic finite-memory testing

Benjamin Renauld · 22 December 2026 · preprint · [Zenodo DOI 10.5281/zenodo.25543312](https://doi.org/10.5281/zenodo.25543312)

How fast can a deterministic machine with N possible states learn a fixed bit from independent readings? For known symmetric accuracy p and worst truth and start, this work gives the exact asymptotic exponent over the entire closed interval. It also classifies every interior corner. The endpoints have zero optimal error from two states on. The ordinary exponent inside the interval is zero at the center, where the one-sided derivatives are −4 and 4.

[Read the paper](Renauld-Exact-Exponent.pdf) · [Full theorem](extension/FullReview.lean) · [Base theorem](src/Review.lean) · [Proof guide](PROOF-GUIDE.md) · [Referee questions](REVIEW.md)

This paper answers the finite-word question in [Infinitely many corners in deterministic finite-memory testing](https://doi.org/10.5281/zenodo.25196532). It does not address arbitrary asymmetric observation laws or a machine that is unaware of its sensor orientation.

## Evidence

The clean local base replay used zero previous project objects and installed Lean 4.19.0 and mathlib. The four additional modules were built from source against those 2,676 base objects. See the [base log](evidence/Review.log), [full-interval log](evidence/FullReview.log) and [provenance](evidence/SCOPE.md). This is a same-host verification. Independent replication and peer review remain open.

Run python verify.py in the extracted root for file integrity and recorded dependency checks. Inspect the scripts before running them. To check the mathematics independently complete both stages below on a separate installation.

## Quick checks without Lean

Extract the ZIP to a short path. Run the following commands from its top directory with Python 3.10 or later. Standard library only.

```
python rebuild.py --sources
python example.py
```

The first command checks the list and SHA-256 digest of every Lean source, its direct imports, reachability from Review, and a conservative textual scan for proof placeholders and selected escape mechanisms. The manifest and runner are themselves covered by SHA256SUMS. Verify that list with `sha256sum -c SHA256SUMS` where available. These checks test integrity. They do not check mathematical validity. The example program uses floating-point arithmetic to reproduce the worked example, compare adjacent endpoint formulas for integer odds 2 through 60, and enumerate all 8! admissible words of length eight for one accuracy. See [example.txt](example.txt) for sample output. None of these approximations enter Lean.

## Stage 1 · Rebuild the base from source

Use Lean 4.19.0 (commit 6caaee8), Python 3.10+, Git, and mathlib4 at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archive excludes compiled objects and third-party libraries. The package pins the mathlib dependency in lakefile.toml. For a separate installation use a standalone checkout with its own dependency cache, as in the local run. Use the actual Lean executable, instead of a version-selecting launcher. The commands below assume Elan, Lake and Git. The setup requires network access on a fresh installation. Other platforms have not been tested for the base.

```sh
git clone https://github.com/leanprover-community/mathlib4.git deps-mathlib
git -C deps-mathlib checkout --detach c44e0c8ee63ca166450922a373c7409c5d26b00b
cd deps-mathlib
lake exe cache get
cd ..
python3 -u rebuild.py --lean "$(elan which lean)" --mathlib deps-mathlib --jobs 2 --out replay
```

On PowerShell the final command is

```powershell
python -u rebuild.py --lean (elan which lean) --mathlib deps-mathlib --jobs 2 --out replay
```

For an existing pinned installation substitute the path to its mathlib directory for deps-mathlib. The runner expects mathlib's own .lake/packages directory to contain built dependencies. The runner replaces LEAN_PATH with the fresh output and the pinned mathlib and dependency library directories. The Lean distribution supplies its own core library. No project object files should be in a dependency folder. Use a clean trust environment and record any local changes. The runner checks the mathlib revision, not the integrity of every installed dependency binary. For stronger independence obtain the toolchain and dependencies separately on another host. The source manifest covers this project only.

## Base resources, interruption and success

There are 1,142 endpoint pairs. A single large endpoint may take several minutes on a desktop. Plan for a long run, potentially multiple days. Module counts are not a linear time estimate. Start with one worker on a memory-constrained host. The optional jobs setting controls concurrent Lean processes. Each uses one Lean thread.

A fresh invocation requires an empty output directory. After an interruption, repeat the same command with `--resume` and the same output path. Resume checks the environment record and the saved object hashes. It is only for a trusted local checkpoint. Never launch two writers in the same directory. If an invocation fails, preserve the first failing log and command line.

A successful new build has all of the following

- Exit code zero and the final message `Verified. See logs/Review.log`.
- 2,676 completed entries in `replay/finished.jsonl` for the base.
- `replay/logs/Review.log` showing the full ordinary limit and the four axiom reports, using only propext, Classical.choice and Quot.sound. Check the actual statement and definitions against the article.
- A separate output directory for each independent attempt. Report the environment file, elapsed time and any warnings alongside the final log.



## Stage 2 · Compile the extension

Use the same compiler, mathlib and trusted base output as in stage 1. Keep the extension output empty before starting.

~~~sh
python3 -B extend.py --lean "$(elan which lean)" --mathlib deps-mathlib --base replay --out extra
~~~

PowerShell

~~~powershell
python -B extend.py --lean (elan which lean) --mathlib deps-mathlib --base replay --out extra
~~~

The driver checks the saved base object digests, builds all four extension files, and checks the nine dependency reports in extra/FullReview.log. Local compiled hashes are provenance, not a cross-platform equality test. For review, compare the actual statements and axiom names.

## Paper and figure

Run python article/plot.py from the repository root to regenerate article/curve.csv and article/curve.tex. In article/ run pdflatex -no-shell-escape main.tex twice with TikZ and Latin Modern installed. Floating-point plots are illustrations. Cross-platform differences can change file hashes, so regenerate from a working copy after verification.

## Attribution

The research originated in the author's Pure Zero Theory project. ChatGPT, Codex, Claude, Gemini and DeepSeek assisted the research process, including conjectures, proofs, implementation, formalization, numerical tests, figures and drafting. See Section 9 for context.

Copyright © 2026 Benjamin Renauld. Original Lean and Python code and configuration are available under [MIT](LICENSE-MIT.txt). The manuscript, diagrams, documentation and logs are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party libraries retain their own terms.
