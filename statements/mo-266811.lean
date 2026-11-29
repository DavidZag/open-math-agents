import Mathlib

/-!
# Extending a positive linear functional on ternary quartics to the integral against a Borel probability measure on x^4 + y^4 + z^4 = 1

Source: https://mathoverflow.net/questions/266811

The question, quoted:

  Let T be a linear functional on the real vector space R[x, y, z]_4 of ternary quartics (i.e.
  homogeneous polynomials of degree 4 in the variables x, y and z). Suppose that T(g) > 0 whenever
  0 != g in R[x, y, z]_4 is nonnegative on R^3, and that T(x^4 + y^4 + z^4) = 1. Does there exist
  a Borel probability measure mu on the hypersurface X defined by x^4 + y^4 + z^4 = 1 such that
  the integral over X of g with respect to mu equals T(g) whenever g in R[x, y, z]_4 is a ternary
  quartic?

`main` states the affirmative answer for every such `T`.

Conventions.
* The variables `x, y, z` are the variables `0, 1, 2` of `MvPolynomial (Fin 3) ℝ`, and a point of
  `R^3` is a function `v : Fin 3 → ℝ`.
* `R[x, y, z]_4` is `MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4`, the real vector space of all
  polynomials that are homogeneous of degree 4 (the zero polynomial included), and `T` is an
  `ℝ`-linear map from it to `ℝ`.
* A quartic `g` is nonnegative on `R^3` when `0 ≤ MvPolynomial.eval v g` for every
  `v : Fin 3 → ℝ`.
* The hypothesis `T(x^4 + y^4 + z^4) = 1` is written as: `T q = 1` for the element `q` of the
  space of quartics whose underlying polynomial is `X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4` (there is exactly
  one such element, because this polynomial is homogeneous of degree 4).
* The hypersurface `X` is the subtype `{v : Fin 3 → ℝ // v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4 = 1}`. Its
  measurable sets are the Borel sets of the subspace topology, so a Borel probability measure on
  `X` is a `MeasureTheory.Measure` on this subtype that satisfies `IsProbabilityMeasure`.
* The integral is the Bochner integral of the continuous function `v ↦ g(v)` on `X`. `X` is
  compact and `mu` is finite, so the function is integrable and the integral has its usual
  meaning.
-/

namespace OMA.S_mo_266811

open MeasureTheory

theorem main :
    ∀ T : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 →ₗ[ℝ] ℝ,
      (∀ g : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4, g ≠ 0 →
        (∀ v : Fin 3 → ℝ, 0 ≤ MvPolynomial.eval v (g : MvPolynomial (Fin 3) ℝ)) → 0 < T g) →
      (∀ q : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4,
        (q : MvPolynomial (Fin 3) ℝ) =
          MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4 → T q = 1) →
      ∃ μ : Measure {v : Fin 3 → ℝ // v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4 = 1},
        IsProbabilityMeasure μ ∧
        ∀ g : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4,
          ∫ v, MvPolynomial.eval (v : Fin 3 → ℝ) (g : MvPolynomial (Fin 3) ℝ) ∂μ = T g := by
  sorry

end OMA.S_mo_266811
