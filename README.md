# palomar-powerful-numbers

A Lean 4 / Mathlib proof that the error term in the Bateman–Grosswald count of powerful numbers
can be lowered below `x^(1/6)`, in the form stated in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) as
`PowerfulNumbersDensity.error_term_improvement`
(`FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean`).

The proof rests on OpenAI's Lean proof that `ζ(s) ≠ 0` for `Re s > 7/8`
([openai/math](https://github.com/openai/math), theorem
`OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re`), which is included here in full. Of the 3010
proof modules of this repository, 2943 are that development and the two libraries it vendors;
they are not the work of this repository's author (`NOTICE`).

## What is proved

A positive integer `n` is powerful if `p² ∣ n` for every prime `p ∣ n`. Let `Q(x)` be the number
of powerful `n` with `1 ≤ n ≤ x`, `A = ζ(3/2)/ζ(3)` and `B = ζ(2/3)/ζ(2)`.

**Theorem** (`PowerfulNumbersDensity.error_term_improvement`). There is `δ > 0` with

`Q(x) = A x^(1/2) + B x^(1/3) + O(x^(1/6 - δ))` as `x → ∞`.

`Verify.lean` also proves the same statement with the explicit value `δ = 1/3840`
(`Statements.ErrorTermImprovementExplicit`), and the proof contains the bound
`|M(x)| ≤ K x^(7/8 + ε)` for the Mertens function (`FleetPowerfulNumbers.mertens_bound`).

The definitions `Nat.Full`, `Nat.Powerful`, `Q`, `A`, `B` and the statement are those of
formal-conjectures at commit `3c015386985e74819d9e30929dda3ed181f2d08e`; `Challenge.lean` lists
the line ranges and the differences. P. T. Bateman and E. Grosswald, *On a theorem of Erdős and
Szekeres*, Illinois J. Math. 2 (1958), 88–98, proved the formula with error term `O(x^(1/6))`.

The theorem has no hypothesis and depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## How the proof goes

1. `OAI/` (OpenAI): `ζ(s) ≠ 0` for `Re s > 7/8`. `QuasiRHProved`, `QuasiRHWiring` restate it in
   the form used below.
2. `Kerr/Zeta`, `Kerr/PNT` (the latter copied from PrimeNumberTheoremAnd) and
   `Kerr/NumberTheory/PowerfulNumbers/QuasiRH`: from a zero-free half-plane `Re s > σ₀`,
   `1/2 ≤ σ₀ < 1`, the bound `M(x) = O(x^(σ₀ + ε))` for the Mertens function.
3. The other modules of `Kerr/NumberTheory/PowerfulNumbers`: `Q(x)` is written as a sum over `d`
   of `μ(d) D(x/d⁶)`, where `D(y)` counts pairs `(a, c)` with `a²c³ ≤ y`; the remainder
   `Δ(y) = D(y) - ζ(3/2) y^(1/2) - ζ(2/3) y^(1/3)` satisfies `Δ(y) = O(y^(3/20))`
   (`divisorBound23_three_twentieths`); and `Kerr.PowerfulNumbers.errorTerm_of_bounds`: bounds
   `M(n) = O(n^α)`, `α < 1`, and `Δ(y) = O(y^θ)`, `θ < 1/6`, give the theorem with
   `δ = (1 - α)(1 - 6θ)/24`.
4. With `σ₀ = 7/8`, `ε = 1/16` (so `α = 15/16`) and `θ = 3/20`: `δ = 1/3840`.

The value `1/3840` is what this argument gives from the half-plane `Re s > 7/8`; it is not
optimised.

## Files

| File | Content |
|---|---|
| `Challenge.lean` | The definitions and the theorem statement, copied from formal-conjectures, with proof `sorry`. Imports only Mathlib. This is the statement file for the Palomar registry's Comparator. |
| `Solution.lean` | The same definitions and statement, proved by `FleetPowerfulNumbers.errorTermImprovement`. |
| `comparator.json` | Comparator configuration: `Challenge` against `Solution`, theorem `PowerfulNumbersDensity.error_term_improvement`. |
| `Statements.lean` | The same definitions, and the two statements as propositions. Imports only Mathlib; no proof, no `sorry`. |
| `Verify.lean` | Proves the propositions of `Statements.lean` from the proof modules, proves that the definitions in `Statements.lean`, `Solution.lean` and the proof modules are equal, and prints the axioms. |
| `FleetPowerfulNumbers.lean` and 3009 further modules | The proof (`PORTING.md`). |
| `formalization.yaml` | Metadata in the `formalization.yaml` v0.4 format. |
| `verification/` | Build log, axiom printout, source checks. |

The single `sorry` in this repository is the one in `Challenge.lean`.

## Build

Lean `v4.35.0` and Mathlib `v4.35.0` (`lean-toolchain`, `lake-manifest.json`); no other dependency.

```bash
lake exe cache get
lake build
```

`lake build` compiles every `.lean` file of the repository except the two print scripts in
`verification/`. The 3010 proof modules have 552,708 lines in the source repository; expect a long build.
`verification/README.md` records a build.

## Other formal work on this statement

- Skyler Niedzielski,
  [ChironTheCentaur/rh-lab-powerful-numbers](https://github.com/ChironTheCentaur/rh-lab-powerful-numbers):
  Lean proofs of the two asymptotic formulas of the same formal-conjectures file
  (`asymptotic_erdos_szekeres`, `asymptotic_bateman_grosswald`) and of the conclusion of
  `error_term_improvement` under the hypothesis `RiemannHypothesis`, with `δ = 1/294`
  (`error_term_improvement_of_RH`, 2026-11-26). That work covers the conditional statement with a
  larger `δ`; the statement proved here has no hypothesis. The two have not been compared in Lean.
- [lefttosolve.com](https://lefttosolve.com/p/PowerfulNumbersDensity.error_term_improvement):
  the statement is reduced there, by @ppleskov, to a power saving for the Mertens function, and
  that, by @Katsurado, to a zero-free half-plane and an analytic step, for which @apullin has an
  open pull request. Proofs of the two asymptotic formulas were contributed there by @senamakel,
  @Genbox, @kernl and @Vigants. No proof of `error_term_improvement` is listed there as of
  2026-12-05.
- [openai/math](https://github.com/openai/math): the zero-free half-plane `Re s > 7/8` and its
  Lean proof, used here. It does not contain the application to powerful numbers.
- [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) (A. Kontorovich,
  T. Tao and contributors): source of `Kerr/PNT/` and of `OAI/Vendor/PrimeNumberTheoremAnd/`.
- The source repository of this proof,
  [QuantQJ/weil-gaussian-lean](https://github.com/QuantQJ/weil-gaussian-lean).

## Authorship

James Campbell Ross Stuart Kerr (GitHub: QuantQJ) for the reduction from the zero-free half-plane
to the theorem (`Kerr/NumberTheory`, `Kerr/Zeta`, the top-level modules); OpenAI and the authors
named in `NOTICE` for the rest. The Lean development was prepared with the assistance of AI
systems; every formal statement is checked by the Lean kernel. The port to the module system and
the packaging files of this repository were produced with an AI coding agent (Claude Code).

## Feedback

- If you know an earlier statement, proof or formalization of a result here, please [open an issue](https://github.com/QuantQJ/palomar-powerful-numbers/issues/new) with the reference.
- Reports of an error, a gap in a proof, or a statement that does not say what this README claims are welcome the same way.

## License

Apache-2.0 (`LICENSE`). Third-party text is credited in `NOTICE`.
