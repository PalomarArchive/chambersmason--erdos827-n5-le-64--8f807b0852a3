module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Push

/-!
# A colouring lemma for 3-subsets of a 64-element set

`exists_rainbow_five` is the combinatorial half of the proof of `n 5 ≤ 64`. Colour the
3-subsets of a 64-element set `X` so that, for every pair `P ⊆ X` and every colour `k`, at most
two points `z` give `P ∪ {z}` the colour `k`. Then some 5-subset of `X` has its ten 3-subsets
coloured differently.

The proof is a double count. Suppose every 5-subset contains two 3-subsets of one colour. Fix a
3-subset `T`. At most 3 triples of the colour of `T` meet `T` in two points, and each such pair
lies in `#X - 4` five-subsets. At most `3 * (#X - 3)` triples of the colour of `T` meet `T` in
one point, and each such pair lies in one five-subset. Every five-subset is counted at least
twice. Hence `2 * C(64, 5) ≤ C(64, 3) * (3 * 60 + 3 * 61)`, that is `15249024 ≤ 15124032`, which
is false.
-/

public section

open Finset

namespace Erdos827FiveLe64

variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

/-- A 4-subset `U` of `X` lies in at most `#X - 4` five-subsets of `X`. -/
private theorem card_five_supersets_le {X U : Finset α} (hU : U ⊆ X) (hU4 : #U = 4) :
    #{Y ∈ X.powersetCard 5 | U ⊆ Y} ≤ #X - 4 := by
  have hsub : {Y ∈ X.powersetCard 5 | U ⊆ Y} ⊆ (X \ U).image (fun w => insert w U) := by
    intro Y hY
    rw [mem_filter, mem_powersetCard] at hY
    obtain ⟨⟨hYX, hY5⟩, hUY⟩ := hY
    have h1 : #(Y \ U) = 1 := by rw [card_sdiff_of_subset hUY, hY5, hU4]
    obtain ⟨w, hw⟩ := card_eq_one.mp h1
    have hwm : w ∈ Y \ U := by rw [hw]; exact mem_singleton_self w
    rw [mem_sdiff] at hwm
    refine mem_image.mpr ⟨w, mem_sdiff.mpr ⟨hYX hwm.1, hwm.2⟩, ?_⟩
    calc insert w U = {w} ∪ U := insert_eq w U
      _ = Y \ U ∪ U := by rw [hw]
      _ = Y := sdiff_union_of_subset hUY
  calc #{Y ∈ X.powersetCard 5 | U ⊆ Y}
      ≤ #((X \ U).image (fun w => insert w U)) := card_le_card hsub
    _ ≤ #(X \ U) := card_image_le
    _ = #X - 4 := by rw [card_sdiff_of_subset hU, hU4]

/-- Given a triple `T`, at most 3 triples of the same colour meet `T` in exactly two points. -/
private theorem card_edge_sharing_le {X : Finset α} {c : Finset α → κ}
    (cap : ∀ P ⊆ X, #P = 2 → ∀ k, #{z ∈ X \ P | c (insert z P) = k} ≤ 2)
    {T : Finset α} (hT : T ⊆ X) (hT3 : #T = 3) :
    #{T' ∈ X.powersetCard 3 | #(T ∩ T') = 2 ∧ c T' = c T} ≤ 3 := by
  let f : α → Finset (Finset α) := fun x =>
    (({z ∈ X \ T.erase x | c (insert z (T.erase x)) = c T}).erase x).image
      (fun z => insert z (T.erase x))
  have hsub : {T' ∈ X.powersetCard 3 | #(T ∩ T') = 2 ∧ c T' = c T} ⊆ T.biUnion f := by
    intro T' hT'
    rw [mem_filter, mem_powersetCard] at hT'
    obtain ⟨⟨hT'X, hT'3⟩, hI, hc⟩ := hT'
    have h1 : #(T \ T') = 1 := by
      have := card_sdiff_add_card_inter T T'
      omega
    have h2 : #(T' \ T) = 1 := by
      have := card_sdiff_add_card_inter T' T
      rw [inter_comm] at this
      omega
    obtain ⟨x, hx⟩ := card_eq_one.mp h1
    obtain ⟨z, hz⟩ := card_eq_one.mp h2
    have hxm : x ∈ T ∧ x ∉ T' := by
      rw [← mem_sdiff, hx]; exact mem_singleton_self x
    have hzm : z ∈ T' ∧ z ∉ T := by
      rw [← mem_sdiff, hz]; exact mem_singleton_self z
    have hE : T.erase x = T ∩ T' := by
      rw [← sdiff_singleton_eq_erase, ← hx, sdiff_sdiff_self_left]
    have hT'eq : insert z (T.erase x) = T' := by
      rw [hE, insert_eq, ← hz, inter_comm, sdiff_union_inter]
    rw [mem_biUnion]
    refine ⟨x, hxm.1, mem_image.mpr ⟨z, ?_, hT'eq⟩⟩
    rw [mem_erase, mem_filter, mem_sdiff, hT'eq]
    refine ⟨?_, ⟨hT'X hzm.1, fun hz' => hzm.2 (mem_of_mem_erase hz')⟩, hc⟩
    rintro rfl
    exact hzm.2 hxm.1
  have hf1 : ∀ x ∈ T, #(f x) ≤ 1 := by
    intro x hx
    have hP : T.erase x ⊆ X := (erase_subset x T).trans hT
    have hP2 : #(T.erase x) = 2 := by rw [card_erase_of_mem hx, hT3]
    have hcap := cap (T.erase x) hP hP2 (c T)
    have hxmem : x ∈ {z ∈ X \ T.erase x | c (insert z (T.erase x)) = c T} := by
      rw [mem_filter, mem_sdiff, insert_erase hx]
      exact ⟨⟨hT hx, notMem_erase x T⟩, rfl⟩
    calc #(f x)
        ≤ #(({z ∈ X \ T.erase x | c (insert z (T.erase x)) = c T}).erase x) := card_image_le
      _ = #{z ∈ X \ T.erase x | c (insert z (T.erase x)) = c T} - 1 := card_erase_of_mem hxmem
      _ ≤ 1 := by omega
  calc #{T' ∈ X.powersetCard 3 | #(T ∩ T') = 2 ∧ c T' = c T}
      ≤ #(T.biUnion f) := card_le_card hsub
    _ ≤ #T * 1 := card_biUnion_le_card_mul T f 1 hf1
    _ = 3 := by rw [hT3]

/-- Given a triple `T`, at most `3 * (#X - 3)` triples of the same colour meet `T` in exactly
one point. -/
private theorem card_vertex_sharing_le {X : Finset α} {c : Finset α → κ}
    (cap : ∀ P ⊆ X, #P = 2 → ∀ k, #{z ∈ X \ P | c (insert z P) = k} ≤ 2)
    {T : Finset α} (hT : T ⊆ X) (hT3 : #T = 3) :
    #{T' ∈ X.powersetCard 3 | #(T ∩ T') = 1 ∧ c T' = c T} ≤ 3 * (#X - 3) := by
  let G : α → Finset (Finset α) := fun a =>
    {P' ∈ (X \ T).powersetCard 2 | c (insert a P') = c T}
  have hsub : {T' ∈ X.powersetCard 3 | #(T ∩ T') = 1 ∧ c T' = c T} ⊆
      T.biUnion (fun a => (G a).image (insert a)) := by
    intro T' hT'
    rw [mem_filter, mem_powersetCard] at hT'
    obtain ⟨⟨hT'X, hT'3⟩, hI, hc⟩ := hT'
    obtain ⟨a, ha⟩ := card_eq_one.mp hI
    have ham : a ∈ T ∧ a ∈ T' := by
      rw [← mem_inter, ha]; exact mem_singleton_self a
    rw [mem_biUnion]
    refine ⟨a, ham.1, mem_image.mpr ⟨T'.erase a, ?_, insert_erase ham.2⟩⟩
    rw [mem_filter, mem_powersetCard, insert_erase ham.2, card_erase_of_mem ham.2, hT'3]
    refine ⟨⟨fun y hy => ?_, rfl⟩, hc⟩
    rw [mem_erase] at hy
    refine mem_sdiff.mpr ⟨hT'X hy.2, fun hyT => hy.1 ?_⟩
    have hyI : y ∈ T ∩ T' := mem_inter.mpr ⟨hyT, hy.2⟩
    rw [ha] at hyI
    exact mem_singleton.mp hyI
  have hG1 : ∀ a ∈ T, #((G a).image (insert a)) ≤ #X - 3 := by
    intro a ha
    have hXT : #(X \ T) = #X - 3 := by rw [card_sdiff_of_subset hT, hT3]
    have key : #(G a) * 2 ≤ #(X \ T) * 2 := by
      refine card_mul_le_card_mul (fun (P' : Finset α) (p : α) => p ∈ P') ?_ ?_
      · intro P' hP'
        rw [mem_filter, mem_powersetCard] at hP'
        have hEq : (X \ T).bipartiteAbove (fun (P' : Finset α) (p : α) => p ∈ P') P' = P' := by
          ext p
          rw [bipartiteAbove, mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hP'.1.1 h, h⟩⟩
        rw [hEq, hP'.1.2]
      · intro p hp
        rw [mem_sdiff] at hp
        have hap : a ≠ p := fun h => hp.2 (h ▸ ha)
        have hQ : ({a, p} : Finset α) ⊆ X := by
          intro y hy
          rw [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hT ha
          · exact hp.1
        have hcap := cap {a, p} hQ (card_pair hap) (c T)
        refine le_trans (card_le_card ?_) (le_trans
          (card_image_le (f := fun q => ({p, q} : Finset α))) hcap)
        intro P' hP'
        rw [bipartiteBelow, mem_filter, mem_filter, mem_powersetCard] at hP'
        obtain ⟨⟨⟨hP'sub, hP'2⟩, hP'c⟩, hpP'⟩ := hP'
        have h1 : #(P'.erase p) = 1 := by rw [card_erase_of_mem hpP', hP'2]
        obtain ⟨q, hq⟩ := card_eq_one.mp h1
        have hqm : q ≠ p ∧ q ∈ P' := by
          rw [← mem_erase, hq]; exact mem_singleton_self q
        have hP'eq : ({p, q} : Finset α) = P' := by
          rw [← hq]; exact insert_erase hpP'
        have hqXT := mem_sdiff.mp (hP'sub hqm.2)
        refine mem_image.mpr ⟨q, ?_, hP'eq⟩
        rw [mem_filter, mem_sdiff, mem_insert, mem_singleton]
        refine ⟨⟨hqXT.1, ?_⟩, ?_⟩
        · rintro (rfl | h)
          · exact hqXT.2 ha
          · exact hqm.1 h
        · rw [← hP'c, ← hP'eq, insert_comm, pair_comm q p]
    calc #((G a).image (insert a)) ≤ #(G a) := card_image_le
      _ ≤ #X - 3 := by omega
  calc #{T' ∈ X.powersetCard 3 | #(T ∩ T') = 1 ∧ c T' = c T}
      ≤ #(T.biUnion (fun a => (G a).image (insert a))) := card_le_card hsub
    _ ≤ #T * (#X - 3) := card_biUnion_le_card_mul T _ _ hG1
    _ = 3 * (#X - 3) := by rw [hT3]

/-- `Rel c j Y T`: the set `Y` contains the triple `T` and a second triple `T'` of the same colour
that meets `T` in exactly `j` points. -/
private abbrev Rel (c : Finset α → κ) (j : ℕ) (Y T : Finset α) : Prop :=
  T ⊆ Y ∧ ∃ T' ⊆ Y, #T' = 3 ∧ #(T ∩ T') = j ∧ c T' = c T

/-- **Combinatorial core.** Colour the 3-subsets of a 64-element set `X`. Suppose that for every
pair `P ⊆ X` and every colour `k`, at most two points `z` give `P ∪ {z}` the colour `k`. Then
some 5-subset of `X` has its ten 3-subsets coloured differently. -/
theorem exists_rainbow_five {X : Finset α} {c : Finset α → κ} (hX : #X = 64)
    (cap : ∀ P ⊆ X, #P = 2 → ∀ k, #{z ∈ X \ P | c (insert z P) = k} ≤ 2) :
    ∃ Y ⊆ X, #Y = 5 ∧ ∀ T ⊆ Y, ∀ T' ⊆ Y, #T = 3 → #T' = 3 → c T = c T' → T = T' := by
  classical
  by_contra hcon
  push Not at hcon
  -- `F j`: the 5-subsets that contain two triples of the same colour meeting in `j` points.
  let F : ℕ → Finset (Finset α) := fun j =>
    {Y ∈ X.powersetCard 5 | ∃ T ∈ X.powersetCard 3, Rel c j Y T}
  -- Every 5-subset is in `F 2` or in `F 1`.
  have hcover : X.powersetCard 5 ⊆ F 2 ∪ F 1 := by
    intro Y hY
    obtain ⟨hYX, hY5⟩ := mem_powersetCard.mp hY
    obtain ⟨T, hTY, T', hT'Y, hT3, hT'3, hc, hne⟩ := hcon Y hYX hY5
    have hU : #(T ∪ T') ≤ #Y := card_le_card (union_subset hTY hT'Y)
    have hUI := card_union_add_card_inter T T'
    have hI2 : #(T ∩ T') ≤ 2 := by
      by_contra h
      have hTI : T ∩ T' = T := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact hne (eq_of_subset_of_card_le (inter_eq_left.mp hTI) (by omega))
    have hTP : T ∈ X.powersetCard 3 := mem_powersetCard.mpr ⟨hTY.trans hYX, hT3⟩
    have hI : #(T ∩ T') = 2 ∨ #(T ∩ T') = 1 := by omega
    rw [mem_union]
    rcases hI with hI | hI
    · exact Or.inl (mem_filter.mpr ⟨hY, T, hTP, hTY, T', hT'Y, hT'3, hI, hc.symm⟩)
    · exact Or.inr (mem_filter.mpr ⟨hY, T, hTP, hTY, T', hT'Y, hT'3, hI, hc.symm⟩)
  -- Every member of `F j` is related to at least two triples.
  have hdeg : ∀ j, j ≠ 3 → ∀ Y ∈ F j,
      2 ≤ #((X.powersetCard 3).bipartiteAbove (Rel c j) Y) := by
    intro j hj Y hY
    obtain ⟨hY5, T, hTP, hTY, T', hT'Y, hT'3, hI, hc⟩ := mem_filter.mp hY
    obtain ⟨hYX, -⟩ := mem_powersetCard.mp hY5
    obtain ⟨-, hT3⟩ := mem_powersetCard.mp hTP
    have hne : T ≠ T' := by
      intro h
      rw [← h, inter_self] at hI
      omega
    rw [← card_pair hne]
    refine card_le_card fun S hS => ?_
    rw [mem_insert, mem_singleton] at hS
    rw [bipartiteAbove, mem_filter]
    rcases hS with hS | hS
    · rw [hS]
      exact ⟨hTP, hTY, T', hT'Y, hT'3, hI, hc⟩
    · rw [hS]
      exact ⟨mem_powersetCard.mpr ⟨hT'Y.trans hYX, hT'3⟩, hT'Y, T, hTY, hT3,
        by rwa [inter_comm], hc.symm⟩
  -- Edge-sharing pairs: each triple is related to at most `3 * (#X - 4)` members of `F 2`.
  have hA : #(F 2) * 2 ≤ #(X.powersetCard 3) * (3 * (#X - 4)) := by
    refine card_mul_le_card_mul (Rel c 2) (hdeg 2 (by norm_num)) fun T hTP => ?_
    obtain ⟨hTX, hT3⟩ := mem_powersetCard.mp hTP
    refine le_trans (card_le_card
      (t := ({T' ∈ X.powersetCard 3 | #(T ∩ T') = 2 ∧ c T' = c T}).biUnion
        (fun T' => {Y ∈ X.powersetCard 5 | T ∪ T' ⊆ Y})) fun Y hY => ?_) ?_
    · rw [bipartiteBelow, mem_filter] at hY
      obtain ⟨hYF, hTY, T', hT'Y, hT'3, hI, hc⟩ := hY
      have hY5 := (mem_filter.mp hYF).1
      obtain ⟨hYX, -⟩ := mem_powersetCard.mp hY5
      rw [mem_biUnion]
      exact ⟨T', mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hT'Y.trans hYX, hT'3⟩, hI, hc⟩,
        mem_filter.mpr ⟨hY5, union_subset hTY hT'Y⟩⟩
    · refine le_trans (card_biUnion_le_card_mul _ _ (#X - 4) fun T' hT' => ?_)
        (Nat.mul_le_mul_right _ (card_edge_sharing_le cap hTX hT3))
      obtain ⟨hT'P, hI, -⟩ := mem_filter.mp hT'
      obtain ⟨hT'X, hT'3⟩ := mem_powersetCard.mp hT'P
      have hUI := card_union_add_card_inter T T'
      exact card_five_supersets_le (union_subset hTX hT'X) (by omega)
  -- Vertex-sharing pairs: each triple is related to at most `3 * (#X - 3)` members of `F 1`.
  have hB : #(F 1) * 2 ≤ #(X.powersetCard 3) * (3 * (#X - 3)) := by
    refine card_mul_le_card_mul (Rel c 1) (hdeg 1 (by norm_num)) fun T hTP => ?_
    obtain ⟨hTX, hT3⟩ := mem_powersetCard.mp hTP
    refine le_trans (card_le_card
      (t := ({T' ∈ X.powersetCard 3 | #(T ∩ T') = 1 ∧ c T' = c T}).image (fun T' => T ∪ T'))
      fun Y hY => ?_) (le_trans card_image_le (card_vertex_sharing_le cap hTX hT3))
    rw [bipartiteBelow, mem_filter] at hY
    obtain ⟨hYF, hTY, T', hT'Y, hT'3, hI, hc⟩ := hY
    have hY5 := (mem_filter.mp hYF).1
    obtain ⟨hYX, hY5'⟩ := mem_powersetCard.mp hY5
    have hUI := card_union_add_card_inter T T'
    exact mem_image.mpr ⟨T', mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hT'Y.trans hYX, hT'3⟩, hI, hc⟩,
      eq_of_subset_of_card_le (union_subset hTY hT'Y) (by omega)⟩
  -- The count: `2 * C(64, 5) = 15249024`, but `C(64, 3) * (3 * 60 + 3 * 61) = 15124032`.
  have h5 : #(X.powersetCard 5) = 7624512 := by
    rw [card_powersetCard, hX]
    rfl
  have h3 : #(X.powersetCard 3) = 41664 := by
    rw [card_powersetCard, hX]
    rfl
  have hle := (card_le_card hcover).trans (card_union_le _ _)
  rw [h5] at hle
  rw [h3, hX] at hA hB
  omega

end Erdos827FiveLe64
