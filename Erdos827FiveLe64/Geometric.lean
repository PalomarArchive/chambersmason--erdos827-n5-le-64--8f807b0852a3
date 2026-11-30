module

public import Erdos827FiveLe64.Combinatorial
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# Five points with distinct circumradii among 64 points

`exists_five_distinct_circumradii`: every set of 64 points of the plane with no four on a circle
contains 5 points whose triples never lie on circles of the same radius.

The proof colours each triple by the radius of a circle through it and applies
`exists_rainbow_five`. The geometric input is `geometric_cap`: a centre at distance `r` from two
given points is one of at most two points, and a circle contains at most three points of a set
with no four concyclic points. So at most two points complete a given pair to a triple on a circle
of radius `r`.
-/

@[expose] public section

open Finset EuclideanGeometry

namespace Erdos827FiveLe64

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The points of `S` lie on a circle of radius `r`. -/
def OnCircleOfRadius (S : Finset ℝ²) (r : ℝ) : Prop :=
  ∃ c : ℝ², ∀ p ∈ S, dist p c = r

/-- Different triples of points of `S` never lie on circles of the same radius. -/
def HasDistinctCircumradii (S : Finset ℝ²) : Prop :=
  ∀ T ⊆ S, ∀ T' ⊆ S, T.card = 3 → T'.card = 3 → T ≠ T' →
    ∀ r : ℝ, OnCircleOfRadius T r → ¬ OnCircleOfRadius T' r

/-- No four points of `X` lie on a circle. -/
def NoFourConcyclic (X : Set ℝ²) : Prop :=
  ∀ T ⊆ X, T.ncard = 4 → ¬ Cospherical T

/-- Three different points of the plane lie on at most one circle. -/
private theorem centre_unique {x y z c c' : ℝ²} {r r' : ℝ} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hx : dist x c = r) (hy : dist y c = r) (hz : dist z c = r)
    (hx' : dist x c' = r') (hy' : dist y c' = r') (hz' : dist z c' = r') : c = c' := by
  by_contra hc
  rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hc hxy hx hy hz hx' hy' hz'
    with h | h
  · exact hxz h.symm
  · exact hyz h.symm

/-- A triple of points lies on circles of at most one radius. -/
private theorem radius_unique {T : Finset ℝ²} (hT : #T = 3) {r r' : ℝ}
    (h : OnCircleOfRadius T r) (h' : OnCircleOfRadius T r') : r = r' := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hT
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  have hx : x ∈ ({x, y, z} : Finset ℝ²) := by simp
  have hy : y ∈ ({x, y, z} : Finset ℝ²) := by simp
  have hz : z ∈ ({x, y, z} : Finset ℝ²) := by simp
  have hcc := centre_unique hxy hxz hyz (hc x hx) (hc y hy) (hc z hz) (hc' x hx) (hc' y hy)
    (hc' z hz)
  rw [← hc x hx, ← hc' x hx, hcc]

/-- A circle does not contain four different points of a set with no four concyclic points. -/
private theorem not_four_on_circle {X : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²))
    {a b z w c : ℝ²} {r : ℝ} (ha : a ∈ X) (hb : b ∈ X) (hz : z ∈ X) (hw : w ∈ X)
    (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) (hzw : z ≠ w)
    (hac : dist a c = r) (hbc : dist b c = r) (hzc : dist z c = r) (hwc : dist w c = r) :
    False := by
  classical
  refine hX (↑({a, b, z, w} : Finset ℝ²)) (Finset.coe_subset.mpr fun p hp => ?_) ?_
    ⟨c, r, fun p hp => ?_⟩
  · simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, card_insert_of_notMem, card_insert_of_notMem, card_pair hzw]
    · simp [hzb.symm, hwb.symm]
    · simp [hab, hza.symm, hwa.symm]
  · rw [Finset.mem_coe] at hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption

/-- **Geometric cap.** In a set with no four concyclic points, at most two points complete a
given pair `{a, b}` to a triple on a circle of radius `r`. -/
private theorem geometric_cap {X : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²))
    {a b z₁ z₂ z₃ c₁ c₂ c₃ : ℝ²} {r : ℝ} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
    (h₁ : z₁ ∈ X) (h₂ : z₂ ∈ X) (h₃ : z₃ ∈ X)
    (h₁a : z₁ ≠ a) (h₁b : z₁ ≠ b) (h₂a : z₂ ≠ a) (h₂b : z₂ ≠ b) (h₃a : z₃ ≠ a) (h₃b : z₃ ≠ b)
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃)
    (ha₁ : dist a c₁ = r) (hb₁ : dist b c₁ = r) (hz₁ : dist z₁ c₁ = r)
    (ha₂ : dist a c₂ = r) (hb₂ : dist b c₂ = r) (hz₂ : dist z₂ c₂ = r)
    (ha₃ : dist a c₃ = r) (hb₃ : dist b c₃ = r) (hz₃ : dist z₃ c₃ = r) : False := by
  by_cases h12 : c₁ = c₂
  · subst h12
    exact not_four_on_circle hX ha hb h₁ h₂ hab h₁a h₁b h₂a h₂b h₁₂ ha₁ hb₁ hz₁ hz₂
  · -- `c₁`, `c₂`, `c₃` are at distance `r` from both `a` and `b`, so `c₃` is `c₁` or `c₂`.
    rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab h12
        ((dist_comm c₁ a).trans ha₁) ((dist_comm c₂ a).trans ha₂) ((dist_comm c₃ a).trans ha₃)
        ((dist_comm c₁ b).trans hb₁) ((dist_comm c₂ b).trans hb₂) ((dist_comm c₃ b).trans hb₃)
      with h | h
    · subst h
      exact not_four_on_circle hX ha hb h₁ h₃ hab h₁a h₁b h₃a h₃b h₁₃ ha₃ hb₃ hz₁ hz₃
    · subst h
      exact not_four_on_circle hX ha hb h₂ h₃ hab h₂a h₂b h₃a h₃b h₂₃ ha₃ hb₃ hz₂ hz₃

open Classical in
/-- The colour of a set of points: the radius of a circle through it if there is one, and the
set itself otherwise. For three points the radius is unique (`radius_unique`). -/
private noncomputable def colour (T : Finset ℝ²) : ℝ ⊕ Finset ℝ² :=
  if h : ∃ r, OnCircleOfRadius T r then Sum.inl h.choose else Sum.inr T

private theorem colour_eq_inl {T : Finset ℝ²} (hT : #T = 3) {r : ℝ}
    (h : OnCircleOfRadius T r) : colour T = Sum.inl r := by
  have hex : ∃ r, OnCircleOfRadius T r := ⟨r, h⟩
  rw [colour, dite_eq_left hex, radius_unique hT hex.choose_spec h]

private theorem onCircle_of_colour_eq_inl {T : Finset ℝ²} {r : ℝ}
    (h : colour T = Sum.inl r) : OnCircleOfRadius T r := by
  unfold colour at h
  split_ifs at h with hex
  rw [← Sum.inl.inj h]
  exact hex.choose_spec

private theorem eq_of_colour_eq_inr {T S : Finset ℝ²} (h : colour T = Sum.inr S) : T = S := by
  unfold colour at h
  split_ifs at h with hex
  exact Sum.inr.inj h

open Classical in
/-- The colouring by circumradius satisfies the cap of `exists_rainbow_five`. -/
private theorem colour_cap {X : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²)) :
    ∀ P ⊆ X, #P = 2 → ∀ k, #{z ∈ X \ P | colour (insert z P) = k} ≤ 2 := by
  intro P hP hP2 k
  by_contra hlt
  obtain ⟨z₁, h₁, z₂, h₂, z₃, h₃, h₁₂, h₁₃, h₂₃⟩ := two_lt_card.mp (not_le.mp hlt)
  rw [mem_filter, mem_sdiff] at h₁ h₂ h₃
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hP2
  have ha : a ∈ X := hP (by simp)
  have hb : b ∈ X := hP (by simp)
  have hne : ∀ z, z ∉ ({a, b} : Finset ℝ²) → z ≠ a ∧ z ≠ b := by
    intro z hz
    simpa using hz
  cases k with
  | inl r =>
    obtain ⟨c₁, hc₁⟩ := onCircle_of_colour_eq_inl h₁.2
    obtain ⟨c₂, hc₂⟩ := onCircle_of_colour_eq_inl h₂.2
    obtain ⟨c₃, hc₃⟩ := onCircle_of_colour_eq_inl h₃.2
    exact geometric_cap hX ha hb hab h₁.1.1 h₂.1.1 h₃.1.1
      (hne z₁ h₁.1.2).1 (hne z₁ h₁.1.2).2 (hne z₂ h₂.1.2).1 (hne z₂ h₂.1.2).2
      (hne z₃ h₃.1.2).1 (hne z₃ h₃.1.2).2 h₁₂ h₁₃ h₂₃
      (hc₁ a (by simp)) (hc₁ b (by simp)) (hc₁ z₁ (by simp))
      (hc₂ a (by simp)) (hc₂ b (by simp)) (hc₂ z₂ (by simp))
      (hc₃ a (by simp)) (hc₃ b (by simp)) (hc₃ z₃ (by simp))
  | inr S =>
    have e₁ := eq_of_colour_eq_inr h₁.2
    have e₂ := eq_of_colour_eq_inr h₂.2
    have hmem : z₁ ∈ insert z₂ ({a, b} : Finset ℝ²) := by
      rw [e₂, ← e₁]
      exact mem_insert_self _ _
    rcases mem_insert.mp hmem with h | h
    · exact h₁₂ h
    · exact h₁.1.2 h

/-- Every set of 64 points of the plane with no four concyclic points contains 5 points whose
triples never lie on circles of the same radius. Collinear triples are allowed: they lie on no
circle. -/
theorem exists_five_distinct_circumradii (X : Finset ℝ²) (hX : X.card = 64)
    (hgen : NoFourConcyclic (X : Set ℝ²)) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  classical
  obtain ⟨Y, hYX, hY5, hY⟩ := exists_rainbow_five (c := colour) hX (colour_cap hgen)
  refine ⟨Y, hYX, hY5, fun T hT T' hT' hT3 hT'3 hne r hr hr' => ?_⟩
  exact hne (hY T hT T' hT' hT3 hT'3 ((colour_eq_inl hT3 hr).trans (colour_eq_inl hT'3 hr').symm))

end Erdos827FiveLe64
