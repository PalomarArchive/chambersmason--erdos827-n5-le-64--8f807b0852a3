module

public import Erdos827FiveLe64
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Lattice.Nat

/-!
# Solution

This module restates the definitions of `Challenge.lean` and proves its two theorems. The proof
is in the library `Erdos827FiveLe64`: `Erdos827FiveLe64.exists_rainbow_five` is the counting
argument and `Erdos827FiveLe64.exists_five_distinct_circumradii` applies it to circumradii.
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
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y :=
  Erdos827FiveLe64.exists_five_distinct_circumradii X hX hgen

/-- Erdős Problem 827 for five points: `n 5 ≤ 64`. -/
theorem n_five_le_sixty_four : n 5 ≤ 64 :=
  Nat.sInf_le fun X hX hgen => exists_five_distinct_circumradii X hX hgen.2

end Erdos827
