/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Statements

The claim of this repository, stated with Mathlib notions only. No proofs.

`Full`, `Powerful`, `Q`, `A`, `B` are copied from `google-deepmind/formal-conjectures` at commit
`3c015386985e74819d9e30929dda3ed181f2d08e` (`FormalConjecturesForMathlib/Data/Nat/Full.lean`,
lines 31 and 59; `FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean`, lines 49, 52, 56), hence
the licence header above; here they are in the namespace `Statements`.
`ErrorTermImprovement` is the type of the theorem `PowerfulNumbersDensity.error_term_improvement`
of that file (lines 88-91). `ErrorTermImprovementExplicit` is the same bound with the value
`δ = 1/3840` that the proof produces.

`Verify.lean` proves both from the proof modules and prints the axioms used.
-/

@[expose] public section

open Filter Asymptotics Real

namespace Statements

/-- `n` is `k`-full: `p ^ k ∣ n` for every prime factor `p` of `n`. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

/-- `n` is powerful: `p ^ 2 ∣ n` for every prime factor `p` of `n`. -/
abbrev Powerful : ℕ → Prop := Full 2

/-- `Q x` is the number of powerful integers `n` with `1 ≤ n ≤ x`. -/
noncomputable abbrev Q (x : ℝ) : ℕ := {n : ℕ | 0 < n ∧ Powerful n ∧ (n : ℝ) ≤ x}.ncard

/-- The leading constant `ζ(3/2)/ζ(3)`. -/
noncomputable abbrev A : ℝ := (riemannZeta (3 / 2)).re / (riemannZeta 3).re

/-- The second constant `ζ(2/3)/ζ(2)`, with `ζ(2/3)` given by analytic continuation. -/
noncomputable abbrev B : ℝ := (riemannZeta (2 / 3)).re / (riemannZeta 2).re

/-- There is `δ > 0` with `Q(x) = A x^(1/2) + B x^(1/3) + O(x^(1/6 - δ))` as `x → ∞`.

Source: `google-deepmind/formal-conjectures`,
`FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean`, theorem
`PowerfulNumbersDensity.error_term_improvement`, lines 79-92. The formula with `O(x^(1/6))` is due
to P. T. Bateman and E. Grosswald, *On a theorem of Erdős and Szekeres*, Illinois J. Math. 2 (1958),
88–98. -/
def ErrorTermImprovement : Prop :=
    ∃ δ > (0 : ℝ),
      (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2) - B * x ^ ((1 : ℝ) / 3)) =O[atTop]
        fun x => x ^ ((1 : ℝ) / 6 - δ)

/-- `Q(x) = A x^(1/2) + B x^(1/3) + O(x^(1/6 - 1/3840))` as `x → ∞`: the statement above with the
value of `δ` given by the proof in this repository. -/
def ErrorTermImprovementExplicit : Prop :=
    (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2) - B * x ^ ((1 : ℝ) / 3)) =O[atTop]
      fun x => x ^ ((1 : ℝ) / 6 - 1 / 3840)

end Statements
