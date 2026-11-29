import Mathlib

/-!
# OEIS A331121: which `u` have `a(u) = 4`

Source: https://oeis.org/A331121

A331121: `a(n)` is the smallest positive integer `k` for which `tau(k)` does not divide
`sigma(n)` (offset 1; `tau` is the number of divisors, `sigma` the sum of divisors).

Comment in the entry:

  Conjecture: consecutive u satisfying the equation a(u) = 4 are consecutive elements of a
  sequence defined as follows: (A024614 \ A088535) \ A074384. The conjecture was checked for
  10^6 consecutive integers.

The sentence just before it in the entry uses the same wording for a fact that is an equality of
sets (consecutive t satisfying the equation a(t) = 2 are consecutive elements of A028982, the
squares and twice squares), so the conjecture is stated as the equality of the set of all
`u >= 1` with `a(u) = 4` and the set `(A024614 \ A088535) \ A074384`.

Conventions.
* `tau n` is the number of divisors and `sigma n` the sum of the divisors of `n`, both written
  out with `Nat.divisors`.
* `a n` is the infimum in `ℕ` of the set of positive `k` with `tau k` not dividing `sigma n`.
  For `n >= 1` this set is not empty (`tau` is unbounded, `sigma n >= 1`), so the infimum is the
  smallest such `k`.
* A024614: numbers of the form `x^2 + x*y + y^2` where `x` and `y` are positive integers.
* A088535: `n` representable as `x^2 + x*y + y^2` (with integers `x, y >= 0`, i.e. `n` is in
  A003136) and such that 3 divides `sigma(n)`.
* A074384: solutions of `sigma(x) == 5 (mod 6)`.
-/

namespace OMA.S_oeis_a331121

/-- `tau n` is the number of positive divisors of `n` (A000005). -/
def tau (n : ℕ) : ℕ := n.divisors.card

/-- `sigma n` is the sum of the positive divisors of `n` (A000203). -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- A331121: the smallest positive integer `k` for which `tau k` does not divide `sigma n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ ¬ tau k ∣ sigma n}

/-- A024614: numbers of the form `x^2 + x*y + y^2` with `x`, `y` positive integers. -/
def A024614 : Set ℕ := {n | ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + x * y + y ^ 2}

/-- A088535: numbers representable as `x^2 + x*y + y^2` such that 3 divides `sigma n`. -/
def A088535 : Set ℕ := {n | (∃ x y : ℕ, n = x ^ 2 + x * y + y ^ 2) ∧ 3 ∣ sigma n}

/-- A074384: solutions of `sigma x ≡ 5 (mod 6)`. -/
def A074384 : Set ℕ := {n | sigma n % 6 = 5}

/-- The conjecture: the `u >= 1` with `a(u) = 4` are exactly the elements of
`(A024614 \ A088535) \ A074384`. -/
theorem main : {u : ℕ | 0 < u ∧ a u = 4} = (A024614 \ A088535) \ A074384 := by
  sorry

end OMA.S_oeis_a331121
