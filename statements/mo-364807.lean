import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# MathOverflow 364807: non-totally-geodesic isometric immersions `Sⁿ → S²ⁿ`

Source: https://mathoverflow.net/questions/364807, posed by SubGeo on MathOverflow
(question text CC BY-SA).

The post's explicit question (which parametric representation of `O(n+1, m+1)` might help
with an asserted PDE reformulation) asks for a method; it is context only and is not
formalized. `main` states the existence problem from the post's first paragraph, also
recorded in Dajczer–Tojeiro, *Submanifold Theory: Beyond an Introduction* (Springer, 2019),
Chapter 7 notes (DOI: 10.1007/978-1-4939-9644-5): whether the unit sphere `Sⁿ` admits a non-totally-geodesic isometric
immersion into the unit sphere `S²ⁿ`. The post reports codimension `p < n` as rigid,
examples for `p > n` and for `p = n = 2`, and `p = n ≥ 3` as open. `main` is the
affirmative answer in every open case; its truth value is unknown.

Encoding, with `Sⁿ ⊂ ℝⁿ⁺¹` and `S²ⁿ ⊂ ℝ²ⁿ⁺¹` the unit spheres of `EuclideanSpace`:
* `F` is `C^k` on `ℝⁿ⁺¹` for every finite `k` (that is, `C^∞`). The immersion is the
  restriction of `F` to `Sⁿ`, and every smooth map `Sⁿ → S²ⁿ` extends to such an `F`.
* `F` maps `Sⁿ` into `S²ⁿ`.
* Isometric immersion: `‖DF(x) v‖ = ‖v‖` for `x ∈ Sⁿ` and `v ⊥ x`. This is the pull-back
  metric condition, not preservation of distances. Injectivity is not required.
* Not totally geodesic: `F` agrees on `Sⁿ` with no linear isometry `ℝⁿ⁺¹ → ℝ²ⁿ⁺¹`. The
  totally geodesic isometric immersions `Sⁿ → S²ⁿ` are exactly such restrictions.
-/

namespace OMA.S_mo_364807

/-- MO 364807, affirmative for every `n ≥ 3`: the unit sphere `Sⁿ` admits a smooth
isometric immersion into the unit sphere `S²ⁿ` that is not totally geodesic.
Open problem. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n →
      ∃ F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (2 * n + 1)),
        (∀ k : ℕ, ContDiff ℝ k F) ∧
        (∀ x : EuclideanSpace ℝ (Fin (n + 1)), ‖x‖ = 1 → ‖F x‖ = 1) ∧
        (∀ x v : EuclideanSpace ℝ (Fin (n + 1)),
          ‖x‖ = 1 → inner ℝ x v = 0 → ‖fderiv ℝ F x v‖ = ‖v‖) ∧
        ¬ ∃ L : EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)),
            ∀ x : EuclideanSpace ℝ (Fin (n + 1)), ‖x‖ = 1 → F x = L x := by
  sorry

end OMA.S_mo_364807
