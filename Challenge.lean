module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Lattice.Nat

/-!
# Erdős Problem 827 for five points: `n 5 ≤ 64`

Erdős Problem 827 asks for `n k`, the least `m` such that every set of `m` points of the plane in
general position contains `k` points whose triples determine circles of pairwise different radii.
General position means that no three points lie on a line and no four lie on a circle.

This file states two results.

* `exists_five_distinct_circumradii`: every set of 64 points of the plane with no four on a circle
  contains 5 points whose ten triples never lie on circles of the same radius.
* `n_five_le_sixty_four`: `n 5 ≤ 64`.

The first statement is the mathematical content. It does not assume that no three points are
collinear: a collinear triple lies on no circle. The second statement follows from it. On its own
the second statement is weak, because `sInf ∅ = 0` for sets of natural numbers; the first
statement shows that 64 belongs to the set whose infimum defines `n 5`.

Martínez and Roldán-Pensado (*Points defining triangles with distinct circumradii*, Acta Math.
Hungar. 145 (2015), 136-141, arXiv:1402.6276) state `n 5 ≤ 37`. This file does not prove that
bound. See `README.md` and `REPORT.md` in this repository for the relation to that paper.

The definitions follow `FormalConjectures/ErdosProblems/827.lean` in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures), restated here with
Mathlib alone.
-/

@[expose] public section

open EuclideanGeometry

namespace Erdos827

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The points of `S` lie on a circle of radius `r`: some point `c` is at distance `r` from every
point of `S`. -/
def OnCircleOfRadius (S : Finset ℝ²) (r : ℝ) : Prop :=
  ∃ c : ℝ², ∀ p ∈ S, dist p c = r

/-- Different triples of points of `S` never lie on circles of the same radius. For a set with no
three collinear points, every triple lies on exactly one circle, so this says that the
circumradii of the triples of `S` are pairwise different. -/
def HasDistinctCircumradii (S : Finset ℝ²) : Prop :=
  ∀ T ⊆ S, ∀ T' ⊆ S, T.card = 3 → T'.card = 3 → T ≠ T' →
    ∀ r : ℝ, OnCircleOfRadius T r → ¬ OnCircleOfRadius T' r

/-- No three different points of `X` lie on a line. -/
def NoThreeCollinear (X : Set ℝ²) : Prop :=
  ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X → ∀ ⦃z⦄, z ∈ X → x ≠ y → y ≠ z → x ≠ z →
    ¬ Collinear ℝ {x, y, z}

/-- No four different points of `X` lie on a circle. In the plane, `Cospherical` means lying on a
common circle. -/
def NoFourConcyclic (X : Set ℝ²) : Prop :=
  ∀ T ⊆ X, T.ncard = 4 → ¬ Cospherical T

/-- General position: no three points on a line and no four points on a circle. -/
def InGeneralPosition (X : Set ℝ²) : Prop :=
  NoThreeCollinear X ∧ NoFourConcyclic X

/-- `n k` is the least `m` such that every set of `m` points of the plane in general position
contains `k` points whose triples determine circles of pairwise different radii. It is the infimum
of the set of such `m`, which is `0` if the set is empty. -/
noncomputable def n (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ X : Finset ℝ², X.card = m → InGeneralPosition (X : Set ℝ²) →
    ∃ Y ⊆ X, Y.card = k ∧ HasDistinctCircumradii Y}

/-- Every set of 64 points of the plane with no four on a circle contains 5 points whose ten
triples never lie on circles of the same radius. -/
theorem exists_five_distinct_circumradii (X : Finset ℝ²) (hX : X.card = 64)
    (hgen : NoFourConcyclic (X : Set ℝ²)) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  sorry

/-- Erdős Problem 827 for five points: `n 5 ≤ 64`. -/
theorem n_five_le_sixty_four : n 5 ≤ 64 := by
  sorry

end Erdos827
