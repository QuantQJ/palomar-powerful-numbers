# Port to Lean's module system

Source: https://github.com/QuantQJ/weil-gaussian-lean at commit
`4c72ebdd5a530f2b1439dd09662f430ac305eac0`, Lean `v4.35.0`, Mathlib `v4.35.0`
(revision `56a005855ea17e0b0958f73ec801ae140b0a1679`). Lean and Mathlib versions are unchanged here.

## What was copied

The import closure of the module `FleetPowerfulNumbers`, which contains
`FleetPowerfulNumbers.errorTermImprovement`: 3010 modules, 552,708 lines in the source repository.
The closure was computed by following `import` lines from `FleetPowerfulNumbers`, ignoring
Mathlib and its dependencies. No other file of the source repository is included. Every file keeps
its path and module name. `lake build` compiles every `.lean` file of this repository (outside
`verification/`), so a missing module would be a build error.

| Group | Modules | Lines in source |
|---|---|---|
| top level (author) | 32 | 8,747 |
| `Kerr.NumberTheory` (author) | 10 | 3,188 |
| `Kerr.Zeta` (author) | 4 | 6,444 |
| `Kerr.PNT` (from PrimeNumberTheoremAnd) | 21 | 17,677 |
| `OAI.NumberTheory` (OpenAI) | 2924 | 509,923 |
| `OAI.Vendor.PrimeNumberTheoremAnd` | 4 | 2,597 |
| `OAI.Vendor.RellichKondrachov` | 15 | 4,132 |

The full list of modules with their line counts is in `verification/closure.txt`. No source file
exceeds 10,000 lines (the longest has 4596), so no file was split.

## Rules of the port

The port is done by `verification/port.py` (variant `public`). No statement and no definition is
changed by any rule. For every file that was not already a module (one file,
`Kerr.PNT.EulerMaclaurin`, already was and is copied unchanged):

1. `module` and a blank line are inserted before the first `import` (after the leading comment).
2. Every `import X` becomes `public import X`.
3. `@[expose] public section` is inserted after the imports.
4. In the 126 files that import individual Mathlib modules rather than the root `Mathlib`:
   `public import` lines are added, after the comment `-- added by the module-system port`, for the
   package modules that the file's imports reach only through a non-public import. A file that is
   not a module sees those modules; a module does not. The lines are computed from the import graph
   of the pinned packages.
5. In the 155 files that contain a `private` declaration: `set_option backward.privateInPublic true`
   and `set_option backward.privateInPublic.warn false` are inserted after
   `@[expose] public section`, so that the exposed declarations of the file may refer to its private
   declarations as before.
6. 25 unnamed private instances in 17 files (`private instance : …`) become public instances with a
   generated name `portInst_<module>_<k>`. In a file that is not a module such an instance is used
   by instance search in every importing file; a module does not export a private instance.
7. Individual edits, listed below.
8. In the leading comment of 11 files of the author, the name of the author (given with a middle initial) is written in full.

Files changed by rule 6: `OAI.NumberTheory.DirichletL.Arithmetic.EisensteinEmbedding` (1), `OAI.NumberTheory.DirichletL.Arithmetic.EisensteinIdeals` (3), `OAI.NumberTheory.DirichletL.Cusp.MatrixPhases` (1), `OAI.NumberTheory.DirichletL.GammaDetectorExpansion` (2), `OAI.NumberTheory.DirichletL.GaussSum.FiniteFourier` (1), `OAI.NumberTheory.DirichletL.Hecke.Coordinates` (1), `OAI.NumberTheory.DirichletL.Hecke.Dyadic` (2), `OAI.NumberTheory.DirichletL.Hecke.DyadicMellin` (2), `OAI.NumberTheory.DirichletL.Hecke.Euler` (1), `OAI.NumberTheory.DirichletL.Hecke.IdealBridge` (1), `OAI.NumberTheory.DirichletL.Hecke.IdealOperations` (1), `OAI.NumberTheory.DirichletL.Hecke.LocalEulerIdentities` (2), `OAI.NumberTheory.DirichletL.Hecke.NormFiberCharacters` (2), `OAI.NumberTheory.DirichletL.Hecke.PrimeDyadic` (2), `OAI.NumberTheory.DirichletL.Hecke.Primitive` (1), `OAI.NumberTheory.DirichletL.Hecke.StripActual` (1), `OAI.NumberTheory.DirichletL.PrincipalSignalComparison` (1).

## Individual edits (rule 7)

Proofs in a file that is not a module can unfold every definition of Mathlib. A module can unfold
only the definitions that Mathlib exposes, unless it imports the defining module with `import all`.
Where a proof needed that, the import was added; where a tactic behaved differently, the proof step
was rewritten. Each file below carries a comment line before `module` saying so. No statement was
changed; no `sorry`, axiom or `native_decide` was introduced.

| File | Origin | Edit |
|---|---|---|
| `Kerr.PNT.MediumPNT` | `Kerr.PNT` (from PrimeNumberTheoremAnd) | proof step rewritten: `convert … using 3` stops at a different goal in a module. Old: `convert this using 3 ⏎ apply uIoc_of_le ⏎ exact interval_length_nonneg` New: `rw [uIoc_of_le interval_length_nonneg] ⏎ exact this` |
| `Kerr.PNT.PerronFormula` | `Kerr.PNT` (from PrimeNumberTheoremAnd) | `import all` of `Mathlib.Analysis.Complex.Norm` |

The exact edits are the data of `verification/edits.py`.

## Check

`verification/port_check.py` runs the port again on the source checkout and compares every ported
file of this repository with the result, byte for byte (`verification/port_check.txt`).

## Variants that were tried and not used

- Rules 1-3 alone: fails on names reached through non-public imports and on private declarations.
- `import all` for every import together with `import all` of all of Mathlib: files take much longer
  to elaborate and many exceed the default heartbeat limit.
