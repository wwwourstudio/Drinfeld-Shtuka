# Contributing

Thanks for helping. Pick a task from [ROADMAP.md](ROADMAP.md), fork the repository, and
open a pull request when your task builds clean.

## Rules

1. **No `sorry`, `admit`, or new axioms.** Every `#print axioms` line must report only
   `propext`, `Classical.choice` and `Quot.sound`.
2. **Clean build.** `lake build` must finish with no errors and no warnings. Fix linter
   warnings. Don't turn a linter off globally unless it is already off in that file.
3. **Keep both versions in sync.** The same code lives in `DrinfeldShtukaOneFile.lean` and
   in the modules under `DrinfeldShtuka/`. Change both in the same pull request.
   New parts go at the end of the one-file version and in a new module that imports the
   previous one.
4. **Look up Mathlib names before using them.** Mathlib renames things often (for example
   `isoWhiskerRight` became `Functor.isoWhiskerRight`). Search
   `.lake/packages/mathlib` or the docs at
   https://leanprover-community.github.io/mathlib4_docs/.
5. **Document as you go.** Every new `def` and main `theorem` gets a docstring. Update the
   status in `ROADMAP.md` and the part summary in `README.md` once your task builds.

## Workflow

```bash
curl -fsSL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
lake update
lake exe cache get
lake build
```

To work on one task, put new code in the section the roadmap names. Build often; small steps
are easier to fix when Mathlib's API surprises you.

## Claiming a task

Open an issue titled `Task A1: restriction keeps monomorphisms` (or whichever task), so others
know it is being worked on. Big tasks such as B1 can be split into the numbered sub-steps in
the roadmap.

## Upstreaming

General results that are not about shtukas belong in Mathlib. Gluing sheaves of modules
(B1), restriction keeping monomorphisms (A1), and vector bundles being quasi-coherent (A3)
are good candidates. If you upstream one, replace the local copy with the Mathlib name.
