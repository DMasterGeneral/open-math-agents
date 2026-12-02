import Mathlib.Analysis.LocallyConvex.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# MathOverflow 379467: a weaker Borel lemma for vector-valued functions

Source: "Weaker version of the Borel lemma for vector-valued functions", asked by Jannik Pitt,
https://mathoverflow.net/questions/379467/weaker-version-of-the-borel-lemma-for-vector-valued-functions
This statement was written independently from that primary source.

For a real locally convex space `V` the question compares:
* (i)  `SmoothBorel V`: for every sequence `v : ℕ → V` there is a smooth `f : ℝ → V`
  with `f^(j)(0) = v j` for all `j` (Borel's lemma);
* (ii) `PeanoBorel V`: for every sequence `v : ℕ → V` there is a single `f : ℝ → V` such
  that for every `N`, `f t = ∑_{j=0}^{N} (t^j / j!) • v j + o(|t^N|)` as `t → 0`.

The question notes that (i) fails for general locally convex spaces, calls (ii) weaker, and
asks: is there a space `V` in which (ii) holds but (i) does not?

`main` states the affirmative answer, read literally: such a `V` exists. This file makes no
claim that `main` is true or false; the single `sorry` marks it as unproved.

Conventions:
* `V` is a real topological vector space (`IsTopologicalAddGroup`, `ContinuousSMul ℝ`),
  locally convex and Hausdorff. No normability, metrizability or completeness is assumed.
* Little-o: `(|t| ^ N)⁻¹ • r t → 0` along the punctured neighbourhoods of `0 : ℝ`. In a
  topological vector space this is the usual meaning of `r t = o(|t|^N)`; for locally convex
  `V` it is equivalent to `p (r t) = o(|t|^N)` for every continuous seminorm `p`. Puncturing
  leaves `f 0` unconstrained, which does not affect existence (reset `f 0 := v 0`).
* Smoothness: `D : ℕ → ℝ → V` is a tower in which `D (j + 1) t` is the derivative of `D j`
  at every `t`, i.e. the limit in `V` of the difference quotient. `D 0` is the function `f`
  and `D j = f^(j)`. Continuity of each `D j` is stated explicitly. It is redundant here,
  since differentiability implies continuity via `ContinuousSMul`, and is included only to
  make "smooth" explicit.
* Universe: following repository convention, the witness is sought in `Type` (universe `0`).
  No relationship with witnesses in larger universes is claimed.
-/

namespace OMA.S_mo_379467

/-- Property (ii) of MO 379467. Every sequence `v` is the Taylor sequence at `0` of a single
function `f : ℝ → V` in the Peano-remainder sense: for every `N`,
`f t - ∑_{j ≤ N} (t ^ j / j!) • v j = o(|t| ^ N)` as `t → 0`, `t ≠ 0`. -/
def PeanoBorel (V : Type*) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] : Prop :=
  ∀ v : ℕ → V, ∃ f : ℝ → V, ∀ N : ℕ,
    Filter.Tendsto
      (fun t : ℝ => (|t| ^ N)⁻¹ •
        (f t - ∑ j ∈ Finset.range (N + 1), (t ^ j / (Nat.factorial j : ℝ)) • v j))
      (nhdsWithin (0 : ℝ) ({0} : Set ℝ)ᶜ) (nhds (0 : V))

/-- Property (i) of MO 379467 (Borel's lemma). Every sequence `v` is the sequence of
derivatives at `0` of a smooth `f : ℝ → V`. Here `f = D 0` and `D j = f^(j)`: each `D j` is
continuous, has derivative `D (j + 1) t` at every `t` (as the limit of the difference
quotient in `V`), and satisfies `D j 0 = v j`. -/
def SmoothBorel (V : Type*) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] : Prop :=
  ∀ v : ℕ → V, ∃ D : ℕ → ℝ → V,
    (∀ j : ℕ, Continuous (D j)) ∧
    (∀ (j : ℕ) (t : ℝ),
      Filter.Tendsto (fun h : ℝ => h⁻¹ • (D j (t + h) - D j t))
        (nhdsWithin (0 : ℝ) ({0} : Set ℝ)ᶜ) (nhds (D (j + 1) t))) ∧
    ∀ j : ℕ, D j 0 = v j

/-- MO 379467, literal affirmative reading: there is a real Hausdorff locally convex
topological vector space `V`, with no normability or completeness assumed, in which the
weak Borel property (ii) holds but Borel's lemma (i) fails. No proof or disproof is
claimed. -/
theorem main :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : TopologicalSpace V)
      (_ : IsTopologicalAddGroup V) (_ : ContinuousSMul ℝ V)
      (_ : LocallyConvexSpace ℝ V) (_ : T2Space V),
      PeanoBorel V ∧ ¬ SmoothBorel V := by sorry

end OMA.S_mo_379467
