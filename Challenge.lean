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
# Challenge: the error term in the count of powerful numbers

Let $Q(x)$ be the number of powerful integers $n$ with $1 \le n \le x$ (every prime dividing $n$
divides it at least twice). Bateman and Grosswald [BG58] proved
$$Q(x) = \frac{\zeta(3/2)}{\zeta(3)} x^{1/2} + \frac{\zeta(2/3)}{\zeta(2)} x^{1/3} + O(x^{1/6}).$$
The statement below says that the error term is $O(x^{1/6-\delta})$ for some $\delta > 0$.

The definitions and the statement are copied from `google-deepmind/formal-conjectures` at commit
`3c015386985e74819d9e30929dda3ed181f2d08e`, with the licence header of those files:

* `Nat.Full` and `Nat.Powerful`, with their docstrings, from
  `FormalConjecturesForMathlib/Data/Nat/Full.lean`, lines 27-31 and 54-59;
* `Q`, `A`, `B`, with their docstrings, and the statement of `error_term_improvement`, with the
  `open` line and the namespace, from `FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean`,
  lines 44-56 and 88-91.

Differences from the upstream files, and nothing else:
* `public import FormalConjecturesUtil` (and the Mathlib imports of `Full.lean`) are replaced by
  `public import Mathlib`;
* the attribute line `@[category research solved, question, AMS 11]` on the theorem is omitted,
  because those attributes are defined in `FormalConjecturesUtil`;
* the docstring of the theorem is replaced by a description of the statement (the upstream
  docstring also discusses how the question is answered in the literature);
* the other declarations of the two upstream files (the `Decidable` instances, the lemmas about
  `Nat.Full`, the simproc, and the theorems `asymptotic_erdos_szekeres` and
  `asymptotic_bateman_grosswald`) and their module docstrings are not copied.

[BG58] P. T. Bateman and E. Grosswald, *On a theorem of Erdős and Szekeres*, Illinois J. Math. 2
(1958), 88–98.
-/

@[expose] public section

namespace Nat

/--
A natural number $n$ is said to be $k$-full (or $k$-powerful) if for every prime factor $p$ of $n$,
the $k$-th power $p^k$ also divides $n$.
-/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

/--
A [Powerful number](https://en.wikipedia.org/wiki/Powerful_number) is a natural number $n$ where
for every prime divisor $p$, $p^2$ divides $n$.
Powerful numbers are also known as "squareful", "square-full", or "$2$-full".
-/
abbrev Powerful : ℕ → Prop := (2).Full

end Nat

open Filter Asymptotics Real

namespace PowerfulNumbersDensity

/-- $Q(x)$ is the number of powerful integers $n$ with $1 \le n \le x$. -/
noncomputable abbrev Q (x : ℝ) : ℕ := {n : ℕ | 0 < n ∧ n.Powerful ∧ (n : ℝ) ≤ x}.ncard

/-- The leading constant $\zeta(3/2)/\zeta(3) = 2.173\ldots$ -/
noncomputable abbrev A : ℝ := (riemannZeta (3 / 2)).re / (riemannZeta 3).re

/-- The second-order constant $\zeta(2/3)/\zeta(2)$, where $\zeta(2/3)$ is given by analytic
continuation. -/
noncomputable abbrev B : ℝ := (riemannZeta (2 / 3)).re / (riemannZeta 2).re

/--
There is $\delta > 0$ such that
$$Q(x) = \frac{\zeta(3/2)}{\zeta(3)} x^{1/2} + \frac{\zeta(2/3)}{\zeta(2)} x^{1/3} +
O(x^{1/6 - \delta}),$$
that is, the exponent $1/6$ in the error term of the Bateman–Grosswald asymptotic [BG58] can be
lowered.
-/
theorem error_term_improvement :
    ∃ δ > (0 : ℝ),
      (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2) - B * x ^ ((1 : ℝ) / 3)) =O[atTop]
        fun x => x ^ ((1 : ℝ) / 6 - δ) := by
  sorry

end PowerfulNumbersDensity
