# Verification record

| | |
|---|---|
| Lean | 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), official release, arm64 macOS |
| Mathlib | `v4.35.0`, revision `56a005855ea17e0b0958f73ec801ae140b0a1679`; its dependencies as pinned in `lake-manifest.json` |
| Command | `lake build`, after deleting the project's build directory |
| Result | `Build completed successfully (12061 jobs)`, exit code 0, 2026-12-05, 2221 seconds |

All 3014 project modules (the 3010 proof modules, `Challenge`, `Solution`, `Statements`, `Verify`)
were compiled from source in that run. Mathlib and its dependencies were taken from prebuilt object
files at the pinned revisions.

## Files

- `build.log`: full output of the command. The warnings are linter and deprecation messages from
  the proof modules and `declaration uses sorry` for `Challenge.lean`. There is no error.
- `axioms.txt`: every `depends on axioms` line of `build.log`. The last seven lines are printed by
  `Verify.lean`: `Verify.error_term_improvement`, `Verify.solution_error_term_improvement`,
  `Verify.error_term_improvement_explicit`, `PowerfulNumbersDensity.error_term_improvement` (the
  theorem of `Solution.lean`), `FleetPowerfulNumbers.errorTermImprovement`,
  `FleetPowerfulNumbers.mertens_bound` and `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re` each
  depend on `propext`, `Classical.choice`, `Quot.sound` only. The other lines are printed by proof
  modules about their own lemmas; the line for `StrongPNT` shows `choice` without its namespace
  because that file opens `Classical`.
- `grep.txt`: word search for `sorry`, `axiom`, `native_decide`, `admit` in all `.lean` files.
  Every hit is inside a comment or docstring except the `sorry` of `Challenge.lean`, the placeholder
  proof of the Challenge theorem, which is required there.
- `port.py`, `edits.py`: the script and the individual edits that produced the 3010 ported files
  from the source repository (`PORTING.md`). `closure.txt`: the modules with their line counts in
  the source.
- `port_check.py`, `port_check.txt`: **Port check.** Runs the port again on the source repository at
  commit `4c72ebdd5a530f2b1439dd09662f430ac305eac0`, checks that this repository contains exactly
  the modules of the import closure besides its own four, compares each ported file with the fresh
  result byte for byte (no difference), checks the `module` header and the length of every `.lean`
  file, and repeats the keyword search with comments removed (one hit: the `sorry` of
  `Challenge.lean`).
- `PrintChallenge.lean`, `PrintSolution.lean`, `statement_Challenge.txt`, `statement_Solution.txt`:
  the five definitions and the type of the theorem, printed fully elaborated (`pp.all`) from
  `Challenge` and from `Solution` with `lake env lean verification/PrintChallenge.lean` and the same
  for `PrintSolution.lean`. The two outputs are identical byte for byte.

## Challenge text against upstream

`Challenge.lean` was written from google-deepmind/formal-conjectures at commit
`3c015386985e74819d9e30929dda3ed181f2d08e` (fetched 2026-12-05):
`FormalConjecturesForMathlib/Data/Nat/Full.lean`, lines 1-15 (licence header), 27-31 and 54-59
(`Nat.Full`, `Nat.Powerful` with docstrings); `FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean`,
lines 44-56 (`Q`, `A`, `B` with docstrings) and 88-91 (statement). The attribute line of the theorem
is omitted, the import is `public import Mathlib`, and the docstring of the theorem is replaced.
`Solution.lean` and `Statements.lean` use the same definitions.

## Not done

- Comparator (`lake comparator`, or Palomar's workflow) was not run. On this machine it needs
  a Linux sandbox that is not available. The comparison of the two printouts above is a weaker
  substitute: it shows that the statement and the definitions elaborate to the same terms in both
  modules, and `Verify.lean` shows the axioms.
- No independent kernel (NanoDa and others) was run.
