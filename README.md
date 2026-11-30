# Erdős Problem 827 for five points: n_5 ≤ 64

A Lean 4 proof that every set of 64 points of the plane with no four on a circle contains 5 points whose ten triples never lie on circles of the same radius. In the notation of [Erdős Problem 827](https://www.erdosproblems.com/827) this gives n_5 ≤ 64.

Martínez and Roldán-Pensado state the stronger bound n_5 ≤ 37. This repository does not prove that bound. [REPORT.md](REPORT.md) explains why the published argument for it is incomplete and what the same method does prove.

## The statements

[Challenge.lean](Challenge.lean) states the two results and imports only Mathlib.

- `Erdos827.exists_five_distinct_circumradii`: if `X` is a set of 64 points of the plane and no four points of `X` lie on a circle, then `X` contains 5 points such that no two different triples of them lie on circles of the same radius.
- `Erdos827.n_five_le_sixty_four`: `n 5 ≤ 64`. Here `n k` is the least `m` such that every set of `m` points in general position contains `k` points with pairwise different circumradii. General position means no three points on a line and no four on a circle.

The first statement is the mathematical content. It does not need the assumption that no three points are collinear, because a collinear triple lies on no circle. The second statement follows from the first. `n k` is defined as an infimum of a set of natural numbers, and the infimum of the empty set is 0, so the second statement alone would be weak.

The definitions follow the statement file for this problem in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/827.lean). We checked in the Formal Conjectures environment that the definitions restated here are equal to the originals by `rfl`.

## The proof

Suppose every 5-subset of an `N`-point set contains two triples with the same circumradius. Two triples in a 5-set share an edge or share exactly one vertex. Fix a triple `T`.

- At most 3 triples of the same radius share an edge with `T`. Each such pair lies in `N − 4` five-subsets.
- At most `3(N − 3)` triples of the same radius share exactly one vertex with `T`. Each such pair lies in one five-subset.

Every five-subset is counted at least twice, so `2·C(N,5) ≤ C(N,3)·(3(N − 4) + 3(N − 3))`. At `N = 64` this reads `15,249,024 ≤ 15,124,032`, which is false. At `N = 63` the inequality holds, so this count gives 64 and nothing smaller.

The geometric input is the one the paper uses: given two points and a radius, at most two further points of the set complete the pair to a triple with that circumradius.

In Lean, `Erdos827FiveLe64.exists_rainbow_five` ([Combinatorial.lean](Erdos827FiveLe64/Combinatorial.lean)) is the count, stated for an arbitrary colouring of triples. [Geometric.lean](Erdos827FiveLe64/Geometric.lean) proves the geometric input and applies the count to the colouring by circumradius. [Solution.lean](Solution.lean) restates the definitions of the Challenge and derives its two theorems.

## Relation to the literature

- L. Martínez and E. Roldán-Pensado, *Points defining triangles with distinct circumradii*, Acta Math. Hungar. 145 (2015), 136-141, [arXiv:1402.6276](https://arxiv.org/abs/1402.6276). Theorem 1.2 states n_4 ≤ 9 and n_5 ≤ 37. The proof of the second bound in arXiv v1 does not treat two equal-radius triangles that share an edge. We read arXiv v1 only and did not compare the journal text.
- We do not claim that n_5 ≤ 37 is false. We give no counterexample. Whether it holds is open as far as this work goes.
- The paper redefines general position as "no four on a line or circle" and treats a line as a circle of infinite radius. The Lean statements here use Erdős's convention and say nothing about collinear triples. We expect the same count to cover the paper's convention, because a pair of points then has at most one further point on its line, but we have not formalized that.
- The [discussion thread](https://www.erdosproblems.com/forum/thread/827) for the problem (read on 28 November 2026) reports n_4 = 7, the lower bound n_5 ≥ 9 and the bound n_k ≪ k^5. It gives n_5 ≤ 37 as the published upper bound and does not mention a gap. We did not use or check those results.
- Novelty is unknown. We found no earlier report of this gap in that thread, in a web search, in the follow-up paper [arXiv:1505.05170](https://arxiv.org/abs/1505.05170), or in the Palomar registry. This was not a thorough literature search.

## What was checked

- `lake build` succeeds with Lean 4 v4.35.0 and Mathlib v4.35.0. The proof contains no `sorry`.
- `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for both theorems.
- `lake comparator` accepted the Solution against the Challenge on the author's machine: the Lean kernel, nanoda and con-ron all accepted it. That run had the sandbox disabled, so it is not an independent check. The CI in this repository runs the same comparison with the sandbox.

## How this was produced

An AI agent (Claude, model Claude Fable 5.2, running in Claude Code) found the gap, derived the count and wrote the Lean proof, the statement file and this documentation. The human author set the task and approved publication. No human mathematician has reviewed the mathematics or the reading of the paper. [formalization.yaml](formalization.yaml) records this in structured form.

## Build

```bash
lake exe cache get
```

```bash
lake build
```

`scripts/verify-comparator.sh` runs `lake comparator` as the [Palomar registry](https://palomar-registry.org/) does. It needs Linux with `bwrap`.

## Licence

Apache-2.0. See [LICENSE](LICENSE). The files in `scripts/` come from the [Palomar starter template](https://github.com/PalomarRegistry/PalomarTemplate), which is also Apache-2.0.
