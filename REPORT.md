# Erdős Problem 827: a gap in the proof of n_5 ≤ 37, and a machine-checked bound n_5 ≤ 64

28 November 2026

## The claim

Erdős Problem 827 asks for n_k, the least number such that any n_k points of the plane in general position contain k points whose triples all have different circumradii. Martínez and Roldán-Pensado (*Points defining triangles with distinct circumradii*, Acta Math. Hungar. 145 (2015), 136-141, arXiv:1402.6276) state in Theorem 1.2 that n_4 ≤ 9 and n_5 ≤ 37, and prove both in Section 3. This report refers to the arXiv text (v1, the only version posted there). We have not compared it with the journal text.

## The step that fails

The proof of n_5 ≤ 37 takes 37 points in which every 5-point subset G contains two triangles with the same circumradius. It then says "These two triangles must have a vertex in common" (Section 3, proof of the second part), names that vertex A, and describes the other vertices as two pairs {B,C} and {D,E} with R(ABC) = R(ADE). Two pigeonhole steps give a point A and a pair {B,C} that arise in this way from 36 subsets G. The proof counts the 36 triangles formed by A and the other pair of each G, plus ABC, as 37 triangles at A with one circumradius. With only 36 other points, some point lies in three of them, and three equal-radius triangles on a common edge force four points on a circle.

The description of G by A, {B,C} and {D,E} covers only the case where the two triangles share exactly one vertex. They can also share an edge: ABC and ABD, with the fifth point E of G in neither triangle. The proof does not treat this case. Here G is not determined by A, {B,C} and the other pair: the subsets {A,B,C,D,E} for all 33 choices of E give the same triangle ABD. So 36 subsets need not give 36 triangles. For example, 33 of them can come from one point D with R(ABD) = R(ABC), and the other three from one point D' with R(ACD') = R(ABC). That yields only the triangles ABC, ABD and ACD'. No point other than A lies in three of them, and there is no contradiction.

The proof of n_4 ≤ 9 in the same section is not affected. Two triangles in a 4-point set always share an edge and together determine the set, so the count there is correct.

## What the same method does prove

Counting both cases gives n_5 ≤ 64. Take N points with no four on a circle and suppose every 5-subset contains two triples with the same circumradius. The geometric input is the one the paper uses: for two points a, b and a radius r, at most two further points complete {a,b} to a triple of circumradius r. Fix a triple T. At most 3 triples of the same radius share an edge with T, and each such pair lies in N − 4 five-subsets. At most 3(N − 3) triples of the same radius share exactly one vertex with T, and each such pair lies in one five-subset. Every five-subset is counted at least twice, once from each of its two triples. Hence

    2·C(N,5) ≤ C(N,3)·(3(N − 4) + 3(N − 3)).

At N = 64 the left side is 15,249,024 and the right side is 15,124,032, a contradiction. At N = 63 the inequality holds (14,057,694 ≤ 14,176,827), so this count gives 64 and nothing smaller.

## What is machine-checked

This repository proves `Erdos827.n_five_le_sixty_four : n 5 ≤ 64` in Lean 4 (v4.35.0) with Mathlib, for the definition of `n` used in the Formal Conjectures file `FormalConjectures/ErdosProblems/827.lean`. The proof contains no `sorry` and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The combinatorial count is the theorem `Erdos827FiveLe64.exists_rainbow_five`; the geometric input is `geometric_cap` in `Erdos827FiveLe64/Geometric.lean`. The proof uses only the "no four on a circle" half of general position (`Erdos827.exists_five_distinct_circumradii`).

Lean checks the proof of the bound 64. It does not check the reading of the paper in the section above. That part is an informal argument.

## What is not claimed

This does not show that n_5 ≤ 37 is false, and it gives no counterexample. It shows that the argument in Section 3 of the arXiv version does not prove it. Whether n_5 ≤ 37 holds is left open by this work.

The paper redefines general position as "no four on a line or circle" and treats a line as a circle of infinite radius. The Lean statement uses Erdős's convention (no three on a line, no four on a circle). The variant with collinear triples is not formalized here.
