module

import Challenge

/-! Prints, fully elaborated, the definitions and the type of the theorem of `Challenge.lean`.
Run: `lake env lean verification/PrintChallenge.lean`. The two printouts are compared in
`verification/README.md`. -/

set_option pp.all true
#print Nat.Full
#print Nat.Powerful
#print PowerfulNumbersDensity.Q
#print PowerfulNumbersDensity.A
#print PowerfulNumbersDensity.B
#check @PowerfulNumbersDensity.error_term_improvement
