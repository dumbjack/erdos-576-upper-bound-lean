/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 576 — Upper Bound for $\mathrm{ex}(n; Q_3)$ (Erdős–Simonovits 1970)

*References:*
- [erdosproblems.com/576](https://www.erdosproblems.com/576)
- [ErSi70] Erdős, P. and Simonovits, M., *Some extremal problems in graph theory*.
  Combinatorial theory and its applications, I-III (1970), 377-390.
- [FC] `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/576.lean`
  (upstream reference commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).
-/

@[expose] public section

namespace SimpleGraph

open scoped Finset

/-- `hypercube n` is the `n`-dimensional hypercube graph `Qₙ`: the vertices are the `n`-bit
vectors, and two vertices are adjacent when they differ in exactly one coordinate. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := #{i | u i ≠ v i} = 1
  symm.symm _ _ := by simp [eq_comm]
  loopless.irrefl _ := by simp

instance (n : ℕ) : DecidableRel (hypercube n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (#{i | u i ≠ v i} = 1))

end SimpleGraph

namespace Erdos576

open Asymptotics Filter SimpleGraph

/--
Erdős and Simonovits [ErSi70] proved that $\mathrm{ex}(n;Q_3)\ll n^{8/5}$.
-/
theorem erdos_576.variants.upper_bound :
    (fun n : ℕ => (extremalNumber n (hypercube 3) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (8 / 5 : ℝ)) := by
  sorry

end Erdos576
