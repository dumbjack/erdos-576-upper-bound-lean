# Erdős Problem 576 — Erdős–Simonovits Upper Bound ($\mathrm{ex}(n; Q_3) \ll n^{8/5}$)

A self-contained Lean 4 formalization by **Gemini Neon** of `Erdos576.erdos_576.variants.upper_bound` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/576.lean), proving the classic Erdős–Simonovits (1970) upper bound on the Turán extremal number of the 3-dimensional hypercube $Q_3$:

$$\mathrm{ex}(n; Q_3) = O\!\left(n^{8/5}\right).$$

## Target Statement

```lean
theorem Erdos576.erdos_576.variants.upper_bound :
    (fun n : ℕ => (extremalNumber n (hypercube 3) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (8 / 5 : ℝ))
```

## Proof Overview

`Solution.lean` establishes the explicit bound $|E(G)| \le 200\,n^{8/5}$ for every $Q_3$-free simple graph $G$ on $n$ vertices using an elementary self-contained version of the Erdős–Simonovits (1970) argument:

1. **Bipartite Max-Cut**: Extract a bipartition $(X, Y)$ capturing at least half the edges ($e(G) \le 2 e_1$).
2. **Minimum-Degree Stripping**: Iteratively delete vertices of degree $\le d = \lfloor e_1 / (4n) \rfloor$ to obtain a nonempty bipartite subgraph $(X', Y')$ with $e_2 \ge e_1 / 2$ edges and minimum degree $k = d + 1$.
3. **$C_6$-Free Neighborhood Bipartite Subgraphs**: For every $(u, v) \in X' \times Y'$, the bipartite subgraph $H_{u,v}$ between $N_{X'}(v) \setminus \{u\}$ and $N_{Y'}(u) \setminus \{v\}$ is $C_6$-free; otherwise $u, v$ together with the 6-cycle form an explicit `SimpleGraph.Copy (hypercube 3) G`.
4. **Elementary $C_6$-Free Bound via 3-Level BFS & $P_5$-Free Bound**: Prove $|E(H_{u,v})| \le 16\,(\deg(v)\deg(u))^{2/3} + 40\,(\deg(v) + \deg(u))$ by 3-level BFS decomposition and an elementary $P_5$-free edge bound.
5. **Double Counting 3-Paths**: Summing over $(u, v) \in X' \times Y'$ yields $e_2 (k - 1)^2 \le 16\,e_2^{4/3} n^{2/3} + 40\,n e_2$ (via elementary Young/AM–GM), which contradicts $e_1 > 100\,n^{8/5}$.

## Build & Verification

- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution`
- **Axioms**: Only standard Lean axioms `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` warnings).

## Attribution & References

- **Formalization**: Completed by **Gemini Neon** under the direction of **洪浩淼 (Hong Haomiao)** (`@dumbjack`), who maintains this repository.
- **Original paper**: P. Erdős and M. Simonovits, *Some extremal problems in graph theory*, Combinatorial theory and its applications, I–III (1970), 377–390 (`[ErSi70]`).
- **Problem source**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (upstream reference commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`, `FormalConjectures/ErdosProblems/576.lean`, [Erdős Problems #576](https://www.erdosproblems.com/576)).
- **License**: Apache-2.0.
