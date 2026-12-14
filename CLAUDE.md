# Lean formalization: nonclairvoyant online service with delay on the line

This subproject formalizes results on Online service with delay in Lean 4 with Mathlib.
The structure follows the reference formalization https://github.com/licsth/paging-with-delay-formalization.
Read `status.md` (in this folder) before you start: it lists what is done, the decisions so far, and what comes next.
The user makes all git commits.

## Human-checked files

A human auditor reads only these files, so they must be short and very easy to read:

- `OSD.lean`: the main theorems, under one heading per setting (e.g. nonclairvoyant OSD on uniform lines).
- `Model/`: every definition the main theorems use, in three files:
  - `Model/MetricSpaces.lean`: finite metrics and path lengths, the uniform line, classes of metric spaces (uniform lines).
  - `Model/ProblemDefinition.lean`: the OSD problem: requests, instances, moves, schedules, their cost, and feasibility.
  - `Model/Algorithms.lean`: deterministic and randomized algorithms, onlineness, nonclairvoyance, competitiveness.
- `Algorithms/`: the algorithms, one file each, defined in the model of `Model/`. `Algorithms/ReluctantSweeper.lean` is the algorithm of the upper bound. It documents which algorithm the upper bound uses; the theorem itself only states that an algorithm exists, so this file is not part of the trusted base.

Rules for these files:

- Proofs are one-liners that refer to lemmas under `Proofs/`. All proof code lives under `Proofs/`.
- Definitions are stated the way a reader of the paper would expect them. Prefer plain, explicit conditions over Mathlib abstractions where the abstraction is less familiar (e.g. `∀ bound, ∃ wait, bound ≤ delay wait` instead of `Tendsto`). Every definition has a short docstring in plain words.
- Keep them short. A helper that only proofs need goes under `Proofs/`, not here.
- Never change a definition or statement in these files without the user's approval: they are what the user has checked. Report every change you propose, quoting old and new.
- The upper bound is stated as the existence of an algorithm. The proof one-liner names `ReluctantSweeper.algorithm`, so the reader sees which algorithm it is.

## Proof files

- `Proofs/Basic/`: general facts about the model (e.g. nonclairvoyant implies online).
- `Proofs/<Space>/`: the results for one class of metric spaces, in three parts. For the uniform lines this is `Proofs/Line/`:
  - `Proofs/Line/Shared/`: what both bounds use: path lengths through reals and facts about instances on the uniform line. The proofs work directly in the model of `Model/`, under the hypothesis `input.metric = uniformLine n`.
  - `Proofs/Line/Upper/`: the upper bound: the competitive analysis of `Algorithms/ReluctantSweeper.lean` (unit walks in `UnitWalk.lean`), and the result on the uniform lines (`UniformLine.lean`).
  - `Proofs/Line/Lower/`: the lower bound, and its result on the uniform lines (`UniformLine.lean`).

Organize proofs by the lemmas of the tex notes, but do not reference tex files or their Lemmas in lean code or comments.
If the formal proof needs a different argument or exposes a gap in a note, stop and report it to the user before working around it.

## Standards

- The finished project builds without `sorry`, added axioms, `native_decide` or `unsafe`. `#print axioms` of the main theorems shows only `propext`, `Classical.choice` and `Quot.sound`.
- While work is in progress, `sorry` is allowed in `Proofs/` only; `status.md` lists every remaining `sorry`.

## Building

- Lean `v4.36.0` with Mathlib `v4.36.0` (pinned in `lean-toolchain` and `lakefile.toml`).
- In this folder: `lake exe cache get` once (downloads prebuilt Mathlib; never build Mathlib from source), then `lake build`.
- `.lake/` is ignored by git; never commit it.
- To upgrade Lean, change `lean-toolchain` and the Mathlib `rev` together to the same tag, then `lake update` and `lake exe cache get`.

## Before you end a session

Update `status.md`: what was done, new decisions with their reasons (dated), the remaining `sorry`s, and what comes next. Don't reopen a decision logged there unless the user asks to.
