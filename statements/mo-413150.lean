import Mathlib

/-!
# Is -13/36 the minimum of E[f(a,b,c)f(b,c,d) + f(a,b,c)f(c,d,e)] over symmetric ±1 functions?

Source: https://mathoverflow.net/questions/413150
Credit: @koolkao

## The problem (as the source states it)

Suppose we have a function $f(x,y,z)$ where the inputs are uniform from 0 to 1. The output is
either $+1$ or $-1$. And there is a partial symmetry $f(x,y,z) = f(z,y,x)$.
Tell me what the minimum of this expression is over all functions $f$:
$$E[f(a,b,c)f(b,c,d) + f(a,b,c) f(c,d,e)]$$
[...] I am quite sure the optimal value is $-4/9 + 1/12 = -13/36$, with the associated function
$f' = 1$ iff $2b > a+c$ and $-1$ otherwise. [...] But how can I prove this is optimal among all
such functions $f$?

## Formalization notes

* The exact minimum is not known. What the thread settles (the answer by Jalex Stark, who reports
  that the counterexample was found with Claude) is that the conjectured value `-13/36` is NOT the
  minimum: some admissible `f` gives a strictly smaller value (`-47/128`). `main` states exactly
  this: there is an admissible `f` whose expectation is `< -13/36`. So the asker's conjecture
  is false, and the requested optimality proof cannot exist.
* `a, b, c, d, e` are independent and uniform on `[0, 1]`, so the expectation is the integral
  over `[0, 1]^5` with Lebesgue measure. We write it as the iterated interval integral
  `∫ a in 0..1, ∫ b in 0..1, ∫ c in 0..1, ∫ d in 0..1, ∫ e in 0..1, ...`. Since `f` is required
  to be (jointly) measurable and the integrand is bounded by `2`, Fubini's theorem shows that
  this iterated integral equals the expectation `E[...]` of the source.
* `f` is a function `ℝ → ℝ → ℝ → ℝ` (curried). Only its values on `[0, 1]^3` enter the integral;
  we ask for `f` to take the values `1` or `-1` and to satisfy `f x y z = f z y x` for ALL real
  arguments, which is no weaker than asking it on `[0, 1]^3` (and any `f` on `[0, 1]^3` with these
  properties extends to one on all of `ℝ^3`).
* Measurability of `f` (as a function on `ℝ × ℝ × ℝ`) is the standing assumption implicit in
  taking an expectation; it is part of the claim, so the witness must be measurable.
-/

namespace OMA.S_mo_413150

/-- The conjectured minimum `-13/36` is not the minimum: some measurable symmetric `±1`-valued
`f` makes `E[f(a,b,c)f(b,c,d) + f(a,b,c)f(c,d,e)]` strictly smaller than `-13/36`. -/
theorem main : ∃ f : ℝ → ℝ → ℝ → ℝ,
    Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) ∧
    (∀ x y z : ℝ, f x y z = 1 ∨ f x y z = -1) ∧
    (∀ x y z : ℝ, f x y z = f z y x) ∧
    (∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, ∫ d in (0 : ℝ)..1,
      ∫ e in (0 : ℝ)..1, (f a b c * f b c d + f a b c * f c d e)) < -13 / 36 := by
  sorry

end OMA.S_mo_413150
