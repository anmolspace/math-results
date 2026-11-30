import Mathlib.Tactic.Ring

/-! Polynomial identities for the two-qutrit Werner–Holevo output.
All three Schmidt probabilities are represented by x, y and 1-x-y.
The characteristic polynomial uses the rank-one determinant expansion. -/

namespace QutritWernerHolevo

variable {K : Type*} [CommRing K]

theorem blockPolynomial (s x y : K) :
    let z := 1 - x - y
    let u := s - (1 - 2*x)
    let v := s - (1 - 2*y)
    let w := s - (1 - 2*z)
    u*v*w - x*v*w - y*u*w - z*u*v = s*(s-1)^2 - 4*x*y*z := by
  dsimp
  ring

theorem thirdMoment (x y : K) :
    let z := 1 - x - y
    let m := 2*(x^3 + y^3 + z^3) + 2 + 12*x*y*z
    3*m = 8 + 2*(3*x-1)*(3*y-1)*(3*z-1) := by
  dsimp
  ring

theorem cubicVariation (a t : K) :
    (a+2*t)* (a-t)^2 = a^3 - 3*a*t^2 + 2*t^3 := by ring

theorem dividedResidual (r₀ r₁ r₂ r₃ t : K) :
    t^2*(1-t)*(r₀ + r₁*t + r₂*t^2 + r₃*t^3) =
      r₀*t^2 + (r₁-r₀)*t^3 + (r₂-r₁)*t^4 + (r₃-r₂)*t^5 - r₃*t^6 := by ring

#print axioms blockPolynomial
#print axioms thirdMoment
#print axioms cubicVariation
#print axioms dividedResidual

end QutritWernerHolevo
