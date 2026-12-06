module

public import Statements
public import Solution
public import FleetPowerfulNumbers

/-!
# Verify

Proves the statements of `Statements.lean` from the proof modules, proves that the definitions of
`Statements.lean` agree with the copies used by the proof modules and by `Solution.lean`, and
prints the axioms.
-/

@[expose] public section

namespace Verify

/-! ## Bridges: `Statements` and the proof modules (`Kerr.PowerfulNumbers`) -/

theorem full_eq : Statements.Full = Kerr.PowerfulNumbers.Full := rfl

theorem powerful_eq : Statements.Powerful = Kerr.PowerfulNumbers.Powerful := rfl

theorem Q_eq : Statements.Q = Kerr.PowerfulNumbers.Q := rfl

theorem A_eq : Statements.A = Kerr.PowerfulNumbers.A := rfl

theorem B_eq : Statements.B = Kerr.PowerfulNumbers.B := rfl

theorem errorTermImprovement_iff :
    Statements.ErrorTermImprovement ↔ Kerr.PowerfulNumbers.ErrorTermImprovement := Iff.rfl

/-! ## Bridges: `Statements` and `Solution` (namespaces `Nat` and `PowerfulNumbersDensity`) -/

theorem solution_full_eq : Statements.Full = Nat.Full := rfl

theorem solution_powerful_eq : Statements.Powerful = Nat.Powerful := rfl

theorem solution_Q_eq : Statements.Q = PowerfulNumbersDensity.Q := rfl

theorem solution_A_eq : Statements.A = PowerfulNumbersDensity.A := rfl

theorem solution_B_eq : Statements.B = PowerfulNumbersDensity.B := rfl

/-! ## The statements -/

theorem error_term_improvement : Statements.ErrorTermImprovement :=
  FleetPowerfulNumbers.errorTermImprovement

/-- The theorem of `Solution.lean` has the type recorded in `Statements.lean`. -/
theorem solution_error_term_improvement : Statements.ErrorTermImprovement :=
  PowerfulNumbersDensity.error_term_improvement

/-- The bound with `δ = 1/3840`: `Kerr.PowerfulNumbers.errorTerm_of_bounds` with the Mertens
exponent `α = 15/16` (from the zero-free half-plane `Re s > 7/8`, with `ε = 1/16`) and the divisor
exponent `θ = 3/20`, for which `(1 - α) (1 - 6 θ) / 24 = 1/3840`. -/
theorem error_term_improvement_explicit : Statements.ErrorTermImprovementExplicit := by
  obtain ⟨C₁, hC₁⟩ := Kerr.PowerfulNumbers.mert_bound_of_quasiRH (σ₀ := 7 / 8) (by norm_num)
    (by norm_num) FleetPowerfulNumbers.kerrQuasiRH (ε := 1 / 16) (by norm_num)
  obtain ⟨C₂, hC₂⟩ := Kerr.PowerfulNumbers.divisorBound23_three_twentieths
  have h := Kerr.PowerfulNumbers.errorTerm_of_bounds (α := 7 / 8 + 1 / 16) (θ := 3 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hC₁ hC₂
  have he : (1 : ℝ) / 6 - (1 - (7 / 8 + 1 / 16)) * (1 - 6 * (3 / 20)) / 24 = 1 / 6 - 1 / 3840 := by
    norm_num
  rw [he] at h
  exact h

end Verify

#print axioms Verify.error_term_improvement
#print axioms Verify.solution_error_term_improvement
#print axioms Verify.error_term_improvement_explicit
#print axioms PowerfulNumbersDensity.error_term_improvement
#print axioms FleetPowerfulNumbers.errorTermImprovement
#print axioms FleetPowerfulNumbers.mertens_bound
#print axioms OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re
