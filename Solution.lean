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

Formalized in Lean 4 by **Gemini Neon** for `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/576.lean`, upstream reference commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

*References:*
- [erdosproblems.com/576](https://www.erdosproblems.com/576)
- [ErSi70] Erdős, P. and Simonovits, M., *Some extremal problems in graph theory*.
  Combinatorial theory and its applications, I-III (1970), 377-390.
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

section Proof

/-! ### Part 1: Bipartite Subgraph (Max-Cut) Lemma -/

private def cutEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℕ :=
  ((X ×ˢ (Finset.univ \ X)).filter (fun p => G.Adj p.1 p.2)).card

private lemma cutEdges_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    cutEdges G X = ∑ x ∈ X, ((Finset.univ \ X).filter (G.Adj x)).card := by
  unfold cutEdges
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_filter]

private lemma cutEdges_eq_sum_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    cutEdges G X = ∑ y ∈ Finset.univ \ X, (X.filter (fun x => G.Adj x y)).card := by
  unfold cutEdges
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.card_filter]

private lemma cutEdges_erase_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) {v : V} (hv : v ∈ X) :
    cutEdges G (X.erase v) + ((Finset.univ \ X).filter (G.Adj v)).card =
      cutEdges G X + (X.filter (G.Adj v)).card := by
  have h1 : Finset.univ \ X.erase v = insert v (Finset.univ \ X) := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
      Finset.mem_insert]
    by_cases hvw : w = v
    · subst hvw; simp [hv]
    · simp [hvw]
  have hv_not : v ∉ Finset.univ \ X := by simp [hv]
  rw [cutEdges_eq_sum, cutEdges_eq_sum, h1]
  have hsum_erase :
      ∑ x ∈ X.erase v, ((insert v (Finset.univ \ X)).filter (G.Adj x)).card =
        ∑ x ∈ X.erase v, (((Finset.univ \ X).filter (G.Adj x)).card +
          if G.Adj x v then 1 else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.filter_insert]
    split_ifs with hxv
    · rw [Finset.card_insert_of_notMem]
      simp [hv_not]
    · simp
  rw [hsum_erase, Finset.sum_add_distrib]
  have hsplit : ∑ x ∈ X, ((Finset.univ \ X).filter (G.Adj x)).card =
      ∑ x ∈ X.erase v, ((Finset.univ \ X).filter (G.Adj x)).card +
        ((Finset.univ \ X).filter (G.Adj v)).card := by
    rw [← Finset.sum_erase_add _ _ hv]
  have hdegX : ∑ x ∈ X.erase v, (if G.Adj x v then 1 else 0) =
      (X.filter (G.Adj v)).card := by
    rw [Finset.card_filter, ← Finset.sum_erase_add _ _ hv]
    have hloop : (if G.Adj v v then 1 else 0) = 0 := by simp
    rw [hloop, add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [G.adj_comm]
  omega

private lemma cutEdges_insert_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) {v : V} (hv : v ∉ X) :
    cutEdges G (insert v X) + (X.filter (G.Adj v)).card =
      cutEdges G X + ((Finset.univ \ X).filter (G.Adj v)).card := by
  have hcompl : Finset.univ \ (Finset.univ \ X) = X := by
    ext w; simp
  have hv' : v ∈ Finset.univ \ X := by simp [hv]
  have hsym : ∀ S : Finset V, cutEdges G (Finset.univ \ S) = cutEdges G S := by
    intro S
    rw [cutEdges_eq_sum, cutEdges_eq_sum_right]
    have hss : Finset.univ \ (Finset.univ \ S) = S := by ext w; simp
    rw [hss]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1; ext y; simp [G.adj_comm]
  have h1 := cutEdges_erase_add G (Finset.univ \ X) hv'
  have h2 : (Finset.univ \ X).erase v = Finset.univ \ insert v X := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert]
    tauto
  rw [h2, hsym, hsym, hcompl] at h1
  exact h1

private lemma exists_bipartite_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ X : Finset V, G.edgeFinset.card ≤ 2 * cutEdges G X := by
  obtain ⟨X, _, hmax⟩ := Finset.exists_max_image Finset.univ (cutEdges G) Finset.univ_nonempty
  refine ⟨X, ?_⟩
  have hcut_in : ∀ v ∈ X, (X.filter (G.Adj v)).card ≤ ((Finset.univ \ X).filter (G.Adj v)).card := by
    intro v hv
    have hle := hmax (X.erase v) (Finset.mem_univ _)
    have heq := cutEdges_erase_add G X hv
    omega
  have hcut_out : ∀ v ∈ Finset.univ \ X,
      ((Finset.univ \ X).filter (G.Adj v)).card ≤ (X.filter (G.Adj v)).card := by
    intro v hv
    have hv' : v ∉ X := (Finset.mem_sdiff.mp hv).2
    have hle := hmax (insert v X) (Finset.mem_univ _)
    have heq := cutEdges_insert_add G X hv'
    omega
  have hdeg_split : ∀ v : V,
      G.degree v = (X.filter (G.Adj v)).card + ((Finset.univ \ X).filter (G.Adj v)).card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hpart : G.neighborFinset v = X.filter (G.Adj v) ∪ (Finset.univ \ X).filter (G.Adj v) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hw : w ∈ X <;> simp [hw]
    rw [hpart, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2).1).2 (Finset.mem_filter.mp hw1).1
  have hsum_deg : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hsum_X : ∑ v ∈ X, G.degree v ≤ 2 * cutEdges G X := by
    rw [cutEdges_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [hdeg_split v]
    have := hcut_in v hv
    omega
  have hsum_Y : ∑ v ∈ Finset.univ \ X, G.degree v ≤ 2 * cutEdges G X := by
    rw [cutEdges_eq_sum_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [hdeg_split v]
    have := hcut_out v hv
    have hcomm : (X.filter (G.Adj v)).card = (X.filter (fun x => G.Adj x v)).card := by
      congr 1; ext x; simp [G.adj_comm]
    omega
  have htot : ∑ v : V, G.degree v =
      ∑ v ∈ X, G.degree v + ∑ v ∈ Finset.univ \ X, G.degree v := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    congr 1; ext v; simp
  omega

/-! ### Part 2: Iterative Minimum-Degree Bipartite Stripping -/

private def bipEdges {α β : Type*} (R : α → β → Prop) [DecidableRel R]
    (A : Finset α) (B : Finset β) : ℕ :=
  ((A ×ˢ B).filter (fun p => R p.1 p.2)).card

private lemma bipEdges_eq_sum_left {α β : Type*} (R : α → β → Prop) [DecidableRel R]
    (A : Finset α) (B : Finset β) :
    bipEdges R A B = ∑ a ∈ A, (B.filter (R a)).card := by
  unfold bipEdges
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter]

private lemma bipEdges_eq_sum_right {α β : Type*} (R : α → β → Prop) [DecidableRel R]
    (A : Finset α) (B : Finset β) :
    bipEdges R A B = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  unfold bipEdges
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.card_filter]

private lemma exists_min_deg_bipartite {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R] (dA dB : ℕ) :
    ∀ (m : ℕ) (A : Finset α) (B : Finset β), A.card + B.card ≤ m →
      dA * A.card + dB * B.card < bipEdges R A B →
      ∃ A' ⊆ A, ∃ B' ⊆ B,
        bipEdges R A B - (dA * A.card + dB * B.card) ≤ bipEdges R A' B' ∧
        0 < bipEdges R A' B' ∧
        (∀ a ∈ A', dA < (B'.filter (R a)).card) ∧
        (∀ b ∈ B', dB < (A'.filter (fun a => R a b)).card) := by
  intro m
  induction m with
  | zero =>
    intro A B hm hlt
    have hA : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hA
    simp [bipEdges] at hlt
  | succ m ih =>
    intro A B hm hlt
    by_cases hA : ∃ a ∈ A, (B.filter (R a)).card ≤ dA
    · obtain ⟨a, ha, hdeg⟩ := hA
      have hcard : (A.erase a).card + B.card ≤ m := by
        have := Finset.card_erase_of_mem ha
        have := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      have he : bipEdges R A B = bipEdges R (A.erase a) B + (B.filter (R a)).card := by
        rw [bipEdges_eq_sum_left, bipEdges_eq_sum_left, ← Finset.sum_erase_add _ _ ha]
      have hAc : dA * A.card = dA * (A.erase a).card + dA := by
        rw [← Finset.card_erase_add_one ha, mul_add, mul_one]
      have hlt' : dA * (A.erase a).card + dB * B.card < bipEdges R (A.erase a) B := by
        omega
      obtain ⟨A', hA'sub, B', hB'sub, hdiff, hpos, hda, hdb⟩ := ih (A.erase a) B hcard hlt'
      refine ⟨A', hA'sub.trans (Finset.erase_subset a A), B', hB'sub, ?_, hpos, hda, hdb⟩
      omega
    · by_cases hB : ∃ b ∈ B, (A.filter (fun a => R a b)).card ≤ dB
      · obtain ⟨b, hb, hdeg⟩ := hB
        have hcard : A.card + (B.erase b).card ≤ m := by
          have := Finset.card_erase_of_mem hb
          have := Finset.card_pos.mpr ⟨b, hb⟩
          omega
        have he : bipEdges R A B = bipEdges R A (B.erase b) + (A.filter (fun a => R a b)).card := by
          rw [bipEdges_eq_sum_right, bipEdges_eq_sum_right, ← Finset.sum_erase_add _ _ hb]
        have hBc : dB * B.card = dB * (B.erase b).card + dB := by
          rw [← Finset.card_erase_add_one hb, mul_add, mul_one]
        have hlt' : dA * A.card + dB * (B.erase b).card < bipEdges R A (B.erase b) := by
          omega
        obtain ⟨A', hA'sub, B', hB'sub, hdiff, hpos, hda, hdb⟩ := ih A (B.erase b) hcard hlt'
        refine ⟨A', hA'sub, B', hB'sub.trans (Finset.erase_subset b B), ?_, hpos, hda, hdb⟩
        omega
      · refine ⟨A, Finset.Subset.rfl, B, Finset.Subset.rfl, Nat.sub_le _ _, by omega, ?_, ?_⟩
        · intro a ha
          by_contra hc
          exact hA ⟨a, ha, by omega⟩
        · intro b hb
          by_contra hc
          exact hB ⟨b, hb, by omega⟩

/-! ### Part 3: Bipartite $P_5$-Free Edge Bound -/

private lemma p5_free_edge_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R] (U : Finset α) :
    ∀ (m : ℕ) (W : Finset β), W.card ≤ m →
      (∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ u₃ ∈ U, ∀ w₁ ∈ W, ∀ w₂ ∈ W,
        u₁ ≠ u₂ → u₂ ≠ u₃ → u₁ ≠ u₃ → w₁ ≠ w₂ →
        R u₁ w₁ → R u₂ w₁ → R u₂ w₂ → R u₃ w₂ → False) →
      bipEdges R U W ≤ U.card + 2 * W.card := by
  intro m
  induction m with
  | zero =>
    intro W hm _
    have hW : W = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hW
    simp [bipEdges]
  | succ m ih =>
    intro W hm hnoP5
    by_cases hlow : ∃ w ∈ W, (U.filter (fun u => R u w)).card ≤ 2
    · obtain ⟨w, hw, hdeg⟩ := hlow
      have hcard : (W.erase w).card ≤ m := by
        have := Finset.card_erase_of_mem hw
        have := Finset.card_pos.mpr ⟨w, hw⟩
        omega
      have hih := ih (W.erase w) hcard fun u₁ hu₁ u₂ hu₂ u₃ hu₃ w₁ hw₁ w₂ hw₂ =>
        hnoP5 u₁ hu₁ u₂ hu₂ u₃ hu₃ w₁ (Finset.mem_of_mem_erase hw₁) w₂ (Finset.mem_of_mem_erase hw₂)
      have he : bipEdges R U W = bipEdges R U (W.erase w) + (U.filter (fun u => R u w)).card := by
        rw [bipEdges_eq_sum_right, bipEdges_eq_sum_right, ← Finset.sum_erase_add _ _ hw]
      have hWc : W.card = (W.erase w).card + 1 := (Finset.card_erase_add_one hw).symm
      omega
    · have hge3 : ∀ w ∈ W, 3 ≤ (U.filter (fun u => R u w)).card := by
        intro w hw
        by_contra hc
        exact hlow ⟨w, hw, by omega⟩
      have hdegU : ∀ u ∈ U, (W.filter (R u)).card ≤ 1 := by
        intro u hu
        by_contra hc
        have h2 : 1 < (W.filter (R u)).card := by omega
        obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp h2
        have hw₁W : w₁ ∈ W := (Finset.mem_filter.mp hw₁).1
        have hw₂W : w₂ ∈ W := (Finset.mem_filter.mp hw₂).1
        have hRu1 : R u w₁ := (Finset.mem_filter.mp hw₁).2
        have hRu2 : R u w₂ := (Finset.mem_filter.mp hw₂).2
        have hu_mem1 : u ∈ U.filter (fun x => R x w₁) := by simp [hu, hRu1]
        have hN1 : 1 ≤ ((U.filter (fun x => R x w₁)).erase u).card := by
          have := hge3 w₁ hw₁W
          have := Finset.card_erase_of_mem hu_mem1
          omega
        obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp
          (by omega : 0 < ((U.filter (fun x => R x w₁)).erase u).card)
        have hu₁_ne : u₁ ≠ u := (Finset.mem_erase.mp hu₁).1
        have hu₁_U : u₁ ∈ U := (Finset.mem_filter.mp (Finset.mem_erase.mp hu₁).2).1
        have hRu1' : R u₁ w₁ := (Finset.mem_filter.mp (Finset.mem_erase.mp hu₁).2).2
        have hu_mem2 : u ∈ U.filter (fun x => R x w₂) := by simp [hu, hRu2]
        have hN2 : 1 ≤ (((U.filter (fun x => R x w₂)).erase u).erase u₁).card := by
          have h3 := hge3 w₂ hw₂W
          have he1 : ((U.filter (fun x => R x w₂)).erase u).card =
              (U.filter (fun x => R x w₂)).card - 1 :=
            Finset.card_erase_of_mem hu_mem2
          have he2 : (((U.filter (fun x => R x w₂)).erase u).erase u₁).card ≥
              ((U.filter (fun x => R x w₂)).erase u).card - 1 :=
            Finset.pred_card_le_card_erase
          omega
        obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp
          (by omega : 0 < (((U.filter (fun x => R x w₂)).erase u).erase u₁).card)
        have hu₃_ne1 : u₃ ≠ u₁ := (Finset.mem_erase.mp hu₃).1
        have hu₃_ne2 : u₃ ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃).2).1
        have hu₃_U : u₃ ∈ U :=
          (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃).2).2).1
        have hRu3' : R u₃ w₂ :=
          (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃).2).2).2
        exact hnoP5 u₁ hu₁_U u hu u₃ hu₃_U w₁ hw₁W w₂ hw₂W hu₁_ne hu₃_ne2.symm hu₃_ne1.symm
          hne hRu1' hRu1 hRu2 hRu3'
      calc bipEdges R U W = ∑ u ∈ U, (W.filter (R u)).card := bipEdges_eq_sum_left R U W
        _ ≤ ∑ _u ∈ U, 1 := Finset.sum_le_sum hdegU
        _ = U.card := by simp
        _ ≤ U.card + 2 * W.card := Nat.le_add_right _ _

/-! ### Part 4: $C_6$-Free Bipartite Turán Bound -/

private lemma rpow_two_thirds_contra (e a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hub : e ^ 3 < 2048 * (a * b) ^ 2)
    (hlb : 16 * ((a : ℝ) * (b : ℝ)) ^ (2 / 3 : ℝ) < (e : ℝ)) : False := by
  have hbase : (0 : ℝ) ≤ 16 * ((a : ℝ) * (b : ℝ)) ^ (2 / 3 : ℝ) := by positivity
  have hpow : (16 * ((a : ℝ) * (b : ℝ)) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) < (e : ℝ) ^ (3 : ℕ) :=
    pow_lt_pow_left₀ hlb hbase (by norm_num)
  have hsimp : (16 * ((a : ℝ) * (b : ℝ)) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) =
      4096 * ((a : ℝ) * (b : ℝ)) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (((a : ℝ) * (b : ℝ)) ^ (2 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (a : ℝ) * (b : ℝ))]
    norm_num
  have hub_r : (e : ℝ) ^ 3 < (2048 : ℝ) * ((a : ℝ) * (b : ℝ)) ^ 2 := by
    exact_mod_cast hub
  have hAB_pos : (0 : ℝ) < ((a : ℝ) * (b : ℝ)) ^ 2 := by positivity
  linarith

private lemma c6_free_bipartite_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R] (A : Finset α) (B : Finset β)
    (hnoC6 : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ a₃ ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B,
      a₁ ≠ a₂ → a₂ ≠ a₃ → a₁ ≠ a₃ → b₁ ≠ b₂ → b₂ ≠ b₃ → b₁ ≠ b₃ →
      R a₁ b₁ → R a₂ b₁ → R a₂ b₂ → R a₃ b₂ → R a₃ b₃ → R a₁ b₃ → False) :
    (bipEdges R A B : ℝ) ≤
      16 * ((A.card : ℝ) * (B.card : ℝ)) ^ (2 / 3 : ℝ) + 40 * ((A.card : ℝ) + (B.card : ℝ)) := by
  by_contra hlt
  push Not at hlt
  set e := bipEdges R A B
  have hApos : 0 < A.card := by
    by_contra hc
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
    have he0 : e = 0 := by simp [e, bipEdges, hA0]
    rw [he0] at hlt
    have hnonneg : (0 : ℝ) ≤ 16 * ((A.card : ℝ) * (B.card : ℝ)) ^ (2 / 3 : ℝ) +
        40 * ((A.card : ℝ) + (B.card : ℝ)) := by positivity
    linarith
  have hBpos : 0 < B.card := by
    by_contra hc
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (by omega)
    have he0 : e = 0 := by simp [e, bipEdges, hB0]
    rw [he0] at hlt
    have hnonneg : (0 : ℝ) ≤ 16 * ((A.card : ℝ) * (B.card : ℝ)) ^ (2 / 3 : ℝ) +
        40 * ((A.card : ℝ) + (B.card : ℝ)) := by positivity
    linarith
  have he_gt_lin : 40 * (A.card + B.card) < e := by
    have hpow_nn : (0 : ℝ) ≤ 16 * ((A.card : ℝ) * (B.card : ℝ)) ^ (2 / 3 : ℝ) := by positivity
    have h1 : (40 * ((A.card : ℝ) + (B.card : ℝ))) < (e : ℝ) := by linarith
    exact_mod_cast h1
  set dA := e / (4 * A.card)
  set dB := e / (4 * B.card)
  have hdA_ge : 10 ≤ dA := by
    change 10 ≤ e / (4 * A.card)
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have hdB_ge : 10 ≤ dB := by
    change 10 ≤ e / (4 * B.card)
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have hdA_mul : dA * A.card ≤ e / 4 := by
    have h1 : dA * (4 * A.card) ≤ e := Nat.div_mul_le_self e (4 * A.card)
    have h2 : 4 * (dA * A.card) = dA * (4 * A.card) := by ring
    omega
  have hdB_mul : dB * B.card ≤ e / 4 := by
    have h1 : dB * (4 * B.card) ≤ e := Nat.div_mul_le_self e (4 * B.card)
    have h2 : 4 * (dB * B.card) = dB * (4 * B.card) := by ring
    omega
  have hstrip_lt : dA * A.card + dB * B.card < e := by omega
  obtain ⟨A', hA'sub, B', hB'sub, _, hpos', hdegA, hdegB⟩ :=
    exists_min_deg_bipartite R dA dB (A.card + B.card) A B le_rfl hstrip_lt
  have hA'ne : A'.Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    simp [bipEdges, hc] at hpos'
  obtain ⟨r, hr⟩ := hA'ne
  set kA := dA + 1
  set kB := dB + 1
  have hkA_le : kA ≤ (B'.filter (R r)).card := hdegA r hr
  obtain ⟨L₁, hL₁sub, hL₁card⟩ := Finset.exists_subset_card_eq hkA_le
  have hL₁B' : L₁ ⊆ B' := hL₁sub.trans (Finset.filter_subset _ _)
  have hL₁r : ∀ y ∈ L₁, R r y := fun y hy => (Finset.mem_filter.mp (hL₁sub hy)).2
  have hkA_le_B : kA ≤ B.card := by
    calc kA = L₁.card := hL₁card.symm
      _ ≤ B'.card := Finset.card_le_card hL₁B'
      _ ≤ B.card := Finset.card_le_card hB'sub
  set L₂ := (A'.erase r).filter (fun x => ∃ y ∈ L₁, R x y)
  have hL₂A' : L₂ ⊆ A'.erase r := Finset.filter_subset _ _
  have hL₂_ne_r : ∀ x ∈ L₂, x ≠ r := fun x hx => (Finset.mem_erase.mp (hL₂A' hx)).1
  have hL₂_mem_A : ∀ x ∈ L₂, x ∈ A := fun x hx =>
    hA'sub (Finset.mem_of_mem_erase (hL₂A' hx))
  set e₁₂ := bipEdges (fun y x => R x y) L₁ L₂
  -- Lower bound on e₁₂
  have he₁₂_lb : kA * (kB - 1) ≤ e₁₂ := by
    rw [show e₁₂ = ∑ y ∈ L₁, (L₂.filter (fun x => R x y)).card from bipEdges_eq_sum_left _ _ _]
    calc kA * (kB - 1) = ∑ _y ∈ L₁, (kB - 1) := by simp [hL₁card]
      _ ≤ ∑ y ∈ L₁, (L₂.filter (fun x => R x y)).card := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hdeg_y : kB ≤ (A'.filter (fun x => R x y)).card := hdegB y (hL₁B' hy)
        have hsub : (A'.filter (fun x => R x y)).erase r ⊆ L₂.filter (fun x => R x y) := by
          intro x hx
          have hxr : x ≠ r := (Finset.mem_erase.mp hx).1
          have hxA' : x ∈ A' := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).1
          have hRxy : R x y := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxr, hxA'⟩, ⟨y, hy, hRxy⟩⟩, hRxy⟩
        have hr_mem : r ∈ A'.filter (fun x => R x y) := by simp [hr, hL₁r y hy]
        have h1 : kB - 1 ≤ ((A'.filter (fun x => R x y)).erase r).card := by
          have := Finset.card_erase_of_mem hr_mem
          omega
        exact h1.trans (Finset.card_le_card hsub)
  -- Upper bound on e₁₂ via P₅-free lemma
  have he₁₂_ub : e₁₂ ≤ kA + 2 * L₂.card := by
    have hbound := p5_free_edge_bound (fun y x => R x y) L₁ L₂.card L₂ le_rfl
    rw [hL₁card] at hbound
    apply hbound
    intro y₁ hy₁ y₂ hy₂ y₃ hy₃ x₁ hx₁ x₂ hx₂ hy12 hy23 hy13 hx12 h11 h21 h22 h32
    exact hnoC6 r (hA'sub hr) x₁ (hL₂_mem_A x₁ hx₁) x₂ (hL₂_mem_A x₂ hx₂)
      y₁ (hB'sub (hL₁B' hy₁)) y₂ (hB'sub (hL₁B' hy₂)) y₃ (hB'sub (hL₁B' hy₃))
      (hL₂_ne_r x₁ hx₁).symm hx12 (hL₂_ne_r x₂ hx₂).symm hy12 hy23 hy13
      (hL₁r y₁ hy₁) h11 h21 h22 h32 (hL₁r y₃ hy₃)
  have hL₂_lb : kA * (kB - 2) ≤ 2 * L₂.card := by
    have : kA * (kB - 1) = kA * (kB - 2) + kA := by
      have hkB2 : 2 ≤ kB := by omega
      calc kA * (kB - 1) = kA * ((kB - 2) + 1) := by congr 1; omega
        _ = kA * (kB - 2) + kA := by ring
    omega
  -- Level 3
  set L₃ := B' \ L₁
  set e₂₃ := bipEdges R L₂ L₃
  -- Lower bound on e₂₃
  have he₂₃_lb : kA * L₂.card ≤ e₁₂ + e₂₃ := by
    have he₁₂_swap : e₁₂ = ∑ x ∈ L₂, (L₁.filter (R x)).card := bipEdges_eq_sum_right _ _ _
    rw [he₁₂_swap, show e₂₃ = ∑ x ∈ L₂, (L₃.filter (R x)).card from bipEdges_eq_sum_left _ _ _,
      ← Finset.sum_add_distrib]
    calc kA * L₂.card = ∑ _x ∈ L₂, kA := by simp [mul_comm]
      _ ≤ ∑ x ∈ L₂, ((L₁.filter (R x)).card + (L₃.filter (R x)).card) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hdeg_x : kA ≤ (B'.filter (R x)).card :=
          hdegA x (Finset.mem_of_mem_erase (hL₂A' hx))
        have hpart : B'.filter (R x) = L₁.filter (R x) ∪ L₃.filter (R x) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_union, L₃, Finset.mem_sdiff]
          by_cases hy : y ∈ L₁
          · simp [hy, hL₁B' hy]
          · simp [hy]
        have hdisj : Disjoint (L₁.filter (R x)) (L₃.filter (R x)) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy2).1).2 (Finset.mem_filter.mp hy1).1
        rw [hpart, Finset.card_union_of_disjoint hdisj] at hdeg_x
        exact hdeg_x
  -- Upper bound on e₂₃
  set L₃_small := L₃.filter (fun z => (L₂.filter (fun x => R x z)).card ≤ 1)
  set L₃_big := L₃.filter (fun z => 2 ≤ (L₂.filter (fun x => R x z)).card)
  let S : β → Finset α := fun y => L₂.filter (fun x => R x y)
  let T : β → Finset β := fun y => L₃_big.filter (fun z => ∀ x ∈ L₂, R x z → R x y)
  have hno_two_y : ∀ z ∈ L₃, ∀ x₁ ∈ L₂, ∀ x₂ ∈ L₂, ∀ y₁ ∈ L₁, ∀ y₂ ∈ L₁,
      x₁ ≠ x₂ → R x₁ z → R x₂ z → R x₁ y₁ → R x₂ y₂ → y₁ = y₂ := by
    intro z hz x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx12 hRx1z hRx2z hRx1y1 hRx2y2
    by_contra hy12
    have hzB' : z ∈ B' := (Finset.mem_sdiff.mp hz).1
    have hz_not_L1 : z ∉ L₁ := (Finset.mem_sdiff.mp hz).2
    have hy1_ne_z : y₁ ≠ z := fun h => hz_not_L1 (h ▸ hy₁)
    have hz_ne_y2 : z ≠ y₂ := fun h => hz_not_L1 (h.symm ▸ hy₂)
    exact hnoC6 r (hA'sub hr) x₁ (hL₂_mem_A x₁ hx₁) x₂ (hL₂_mem_A x₂ hx₂)
      y₁ (hB'sub (hL₁B' hy₁)) z (hB'sub hzB') y₂ (hB'sub (hL₁B' hy₂))
      (hL₂_ne_r x₁ hx₁).symm hx12 (hL₂_ne_r x₂ hx₂).symm hy1_ne_z hz_ne_y2 hy12
      (hL₁r y₁ hy₁) hRx1y1 hRx1z hRx2z hRx2y2 (hL₁r y₂ hy₂)
  have hT_cover : ∀ z ∈ L₃_big, ∃ y ∈ L₁, z ∈ T y := by
    intro z hz
    have hzL3 : z ∈ L₃ := (Finset.mem_filter.mp hz).1
    have h2 : 1 < (L₂.filter (fun x => R x z)).card := by
      have := (Finset.mem_filter.mp hz).2; omega
    obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp h2
    have hx₁L2 : x₁ ∈ L₂ := (Finset.mem_filter.mp hx₁).1
    have hRx1z : R x₁ z := (Finset.mem_filter.mp hx₁).2
    obtain ⟨y₁, hy₁L1, hRx1y1⟩ := (Finset.mem_filter.mp hx₁L2).2
    refine ⟨y₁, hy₁L1, Finset.mem_filter.mpr ⟨hz, fun x hxL2 hRxz => ?_⟩⟩
    by_cases hxx1 : x = x₁
    · exact hxx1 ▸ hRx1y1
    · obtain ⟨y, hyL1, hRxy⟩ := (Finset.mem_filter.mp hxL2).2
      have heq := hno_two_y z hzL3 x₁ hx₁L2 x hxL2 y₁ hy₁L1 y hyL1 (Ne.symm hxx1) hRx1z hRxz hRx1y1 hRxy
      exact heq ▸ hRxy
  have hT_disj : Set.PairwiseDisjoint (L₁ : Set β) T := by
    intro y₁ hy₁ y₂ hy₂ hy12
    change Disjoint (T y₁) (T y₂)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hzbig : z ∈ L₃_big := (Finset.mem_filter.mp hz1).1
    have hzL3 : z ∈ L₃ := (Finset.mem_filter.mp hzbig).1
    have h2 : 1 < (L₂.filter (fun x => R x z)).card := by
      have := (Finset.mem_filter.mp hzbig).2; omega
    obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp h2
    have hx₁L2 : x₁ ∈ L₂ := (Finset.mem_filter.mp hx₁).1
    have hx₂L2 : x₂ ∈ L₂ := (Finset.mem_filter.mp hx₂).1
    have hRx1z : R x₁ z := (Finset.mem_filter.mp hx₁).2
    have hRx2z : R x₂ z := (Finset.mem_filter.mp hx₂).2
    have hRx1y1 : R x₁ y₁ := (Finset.mem_filter.mp hz1).2 x₁ hx₁L2 hRx1z
    have hRx2y2 : R x₂ y₂ := (Finset.mem_filter.mp hz2).2 x₂ hx₂L2 hRx2z
    exact hy12 (hno_two_y z hzL3 x₁ hx₁L2 x₂ hx₂L2 y₁ hy₁ y₂ hy₂ hx12 hRx1z hRx2z hRx1y1 hRx2y2)
  have hT_sum_card : ∑ y ∈ L₁, (T y).card = L₃_big.card := by
    rw [← Finset.card_biUnion hT_disj]
    congr 1
    ext z
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨y, _, hz⟩; exact (Finset.mem_filter.mp hz).1
    · exact hT_cover z
  have hST_bound : ∀ y ∈ L₁, bipEdges R (S y) (T y) ≤ (S y).card + 2 * (T y).card := by
    intro y hy
    apply p5_free_edge_bound R (S y) (T y).card (T y) le_rfl
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃ z₁ hz₁ z₂ hz₂ hx12 hx23 hx13 hz12 h11 h21 h22 h32
    have hx₁L2 : x₁ ∈ L₂ := (Finset.mem_filter.mp hx₁).1
    have hx₂L2 : x₂ ∈ L₂ := (Finset.mem_filter.mp hx₂).1
    have hx₃L2 : x₃ ∈ L₂ := (Finset.mem_filter.mp hx₃).1
    have hRx1y : R x₁ y := (Finset.mem_filter.mp hx₁).2
    have hRx3y : R x₃ y := (Finset.mem_filter.mp hx₃).2
    have hz₁L3 : z₁ ∈ L₃ := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₁).1).1
    have hz₂L3 : z₂ ∈ L₃ := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₂).1).1
    have hz₁B' : z₁ ∈ B' := (Finset.mem_sdiff.mp hz₁L3).1
    have hz₂B' : z₂ ∈ B' := (Finset.mem_sdiff.mp hz₂L3).1
    have hz₁_ne_y : z₁ ≠ y := fun h => (Finset.mem_sdiff.mp hz₁L3).2 (h ▸ hy)
    have hz₂_ne_y : z₂ ≠ y := fun h => (Finset.mem_sdiff.mp hz₂L3).2 (h ▸ hy)
    exact hnoC6 x₁ (hL₂_mem_A x₁ hx₁L2) x₂ (hL₂_mem_A x₂ hx₂L2) x₃ (hL₂_mem_A x₃ hx₃L2)
      z₁ (hB'sub hz₁B') z₂ (hB'sub hz₂B') y (hB'sub (hL₁B' hy))
      hx12 hx23 hx13 hz12 hz₂_ne_y hz₁_ne_y h11 h21 h22 h32 hRx3y hRx1y
  have he₂₃_big : bipEdges R L₂ L₃_big ≤ ∑ y ∈ L₁, bipEdges R (S y) (T y) := by
    rw [bipEdges_eq_sum_right]
    have hbi : L₃_big = L₁.biUnion T := by
      ext z; simp only [Finset.mem_biUnion]
      exact ⟨hT_cover z, fun ⟨_, _, hz⟩ => (Finset.mem_filter.mp hz).1⟩
    conv_lhs => rw [hbi]
    rw [Finset.sum_biUnion hT_disj]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [bipEdges_eq_sum_right]
    refine Finset.sum_le_sum fun z hz => ?_
    refine Finset.card_le_card fun x hx => ?_
    have hxL2 : x ∈ L₂ := (Finset.mem_filter.mp hx).1
    have hRxz : R x z := (Finset.mem_filter.mp hx).2
    have hRxy : R x y := (Finset.mem_filter.mp hz).2 x hxL2 hRxz
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxL2, hRxy⟩, hRxz⟩
  have he₂₃_small : bipEdges R L₂ L₃_small ≤ L₃_small.card := by
    rw [bipEdges_eq_sum_right]
    calc ∑ z ∈ L₃_small, (L₂.filter (fun x => R x z)).card
        ≤ ∑ _z ∈ L₃_small, 1 := Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2
      _ = L₃_small.card := by simp
  have he₂₃_split : e₂₃ = bipEdges R L₂ L₃_small + bipEdges R L₂ L₃_big := by
    rw [show e₂₃ = ∑ z ∈ L₃, (L₂.filter (fun x => R x z)).card from bipEdges_eq_sum_right _ _ _,
      bipEdges_eq_sum_right, bipEdges_eq_sum_right]
    have hpart : L₃ = L₃_small ∪ L₃_big := by
      ext z; simp only [L₃_small, L₃_big, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hz; by_cases h : (L₂.filter (fun x => R x z)).card ≤ 1
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨hz, by omega⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hdisj : Disjoint L₃_small L₃_big := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have := (Finset.mem_filter.mp hz1).2
      have := (Finset.mem_filter.mp hz2).2
      omega
    conv_lhs => rw [hpart]
    exact Finset.sum_union hdisj
  have hS_sum : ∑ y ∈ L₁, (S y).card = e₁₂ := (bipEdges_eq_sum_left (fun y x => R x y) L₁ L₂).symm
  have hL₃_split : L₃_small.card + L₃_big.card = L₃.card := by
    have hpart : L₃ = L₃_small ∪ L₃_big := by
      ext z; simp only [L₃_small, L₃_big, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hz; by_cases h : (L₂.filter (fun x => R x z)).card ≤ 1
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨hz, by omega⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hdisj : Disjoint L₃_small L₃_big := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have := (Finset.mem_filter.mp hz1).2
      have := (Finset.mem_filter.mp hz2).2
      omega
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hL₃_le_B : L₃.card ≤ B.card :=
    (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_le_card hB'sub)
  have he₂₃_ub : e₂₃ ≤ 2 * B.card + e₁₂ := by
    have hsum : ∑ y ∈ L₁, bipEdges R (S y) (T y) ≤ e₁₂ + 2 * L₃_big.card := by
      calc ∑ y ∈ L₁, bipEdges R (S y) (T y)
          ≤ ∑ y ∈ L₁, ((S y).card + 2 * (T y).card) := Finset.sum_le_sum hST_bound
        _ = ∑ y ∈ L₁, (S y).card + 2 * ∑ y ∈ L₁, (T y).card := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = e₁₂ + 2 * L₃_big.card := by rw [hS_sum, hT_sum_card]
    omega
  -- Pure ℕ algebraic contradiction
  have hmain_nat : (kA - 4) * L₂.card ≤ 2 * kA + 2 * B.card := by
    have hkA4 : 4 ≤ kA := by omega
    have h1 : kA * L₂.card = (kA - 4) * L₂.card + 4 * L₂.card := by
      calc kA * L₂.card = ((kA - 4) + 4) * L₂.card := by congr 1; omega
        _ = (kA - 4) * L₂.card + 4 * L₂.card := by ring
    omega
  have hprod_nat : (kA - 4) * kA * (kB - 2) ≤ 8 * B.card := by
    have h2 : (kA - 4) * (kA * (kB - 2)) ≤ (kA - 4) * (2 * L₂.card) :=
      Nat.mul_le_mul_left _ hL₂_lb
    have h3 : (kA - 4) * (2 * L₂.card) = 2 * ((kA - 4) * L₂.card) := by ring
    have h4 : 2 * ((kA - 4) * L₂.card) ≤ 2 * (2 * kA + 2 * B.card) :=
      Nat.mul_le_mul_left 2 hmain_nat
    have h5 : (kA - 4) * kA * (kB - 2) = (kA - 4) * (kA * (kB - 2)) := by ring
    omega
  have hk_cube : kA * kA * kB ≤ 32 * B.card := by
    have h1 : kA ≤ 2 * (kA - 4) := by omega
    have h2 : kB ≤ 2 * (kB - 2) := by omega
    have h3 : kA * kA * kB ≤ 4 * ((kA - 4) * kA * (kB - 2)) := by
      calc kA * kA * kB ≤ (2 * (kA - 4)) * kA * (2 * (kB - 2)) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul_right kA h1) h2
        _ = 4 * ((kA - 4) * kA * (kB - 2)) := by ring
    omega
  have he_lt_kA : e < 4 * kA * A.card := by
    have := Nat.lt_div_mul_add (a := e) (b := 4 * A.card) (by omega)
    dsimp [kA, dA]
    linarith
  have he_lt_kB : e < 4 * kB * B.card := by
    have := Nat.lt_div_mul_add (a := e) (b := 4 * B.card) (by omega)
    dsimp [kB, dB]
    linarith
  have he_cube_ub : e ^ 3 < 2048 * (A.card * B.card) ^ 2 := by
    calc e ^ 3 = e * e * e := by ring
      _ < (4 * kA * A.card) * (4 * kA * A.card) * (4 * kB * B.card) := by
          have h1 : e * e < (4 * kA * A.card) * (4 * kA * A.card) :=
            Nat.mul_lt_mul_of_lt_of_lt he_lt_kA he_lt_kA
          exact Nat.mul_lt_mul_of_lt_of_lt h1 he_lt_kB
      _ = 64 * (kA * kA * kB) * A.card ^ 2 * B.card := by ring
      _ ≤ 64 * (32 * B.card) * A.card ^ 2 * B.card := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hk_cube))
      _ = 2048 * (A.card * B.card) ^ 2 := by ring
  have he_gt_rpow : 16 * ((A.card : ℝ) * (B.card : ℝ)) ^ (2 / 3 : ℝ) < (e : ℝ) := by
    have : (0 : ℝ) ≤ 40 * ((A.card : ℝ) + (B.card : ℝ)) := by positivity
    linarith
  exact rpow_two_thirds_contra e A.card B.card hApos hBpos he_cube_ub he_gt_rpow

/-! ### Part 5: Elementary Young/AM-GM Bound for $\sum d_i^{2/3}$ -/

private lemma rpow_two_thirds_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (M : ℝ) (hM : 0 < M) (hs : (s.card : ℝ) ≤ M)
    (E : ℝ) (hE : 0 < E) (hsum : ∑ i ∈ s, f i ≤ E) :
    ∑ i ∈ s, (f i) ^ (2 / 3 : ℝ) ≤ E ^ (2 / 3 : ℝ) * M ^ (1 / 3 : ℝ) := by
  set t := E / M
  have ht : 0 < t := div_pos hE hM
  have hpoint : ∀ i ∈ s, (f i) ^ (2 / 3 : ℝ) * t ^ (1 / 3 : ℝ) ≤ (2 / 3 : ℝ) * f i + (1 / 3 : ℝ) * t := by
    intro i hi
    have hfi : 0 ≤ f i := hf i hi
    set a := (f i) ^ (1 / 3 : ℝ)
    set b := t ^ (1 / 3 : ℝ)
    have ha : 0 ≤ a := Real.rpow_nonneg hfi _
    have hb : 0 ≤ b := Real.rpow_nonneg ht.le _
    have ha3 : a ^ 3 = f i := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hfi]; norm_num
    have hb3 : b ^ 3 = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
    have ha2 : a ^ 2 = (f i) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hfi]; norm_num
    rw [← ha2]
    have hcube : 0 ≤ (a - b) ^ 2 * (2 * a + b) := by positivity
    linarith [ha3, hb3]
  have hsum_le : (∑ i ∈ s, (f i) ^ (2 / 3 : ℝ)) * t ^ (1 / 3 : ℝ) ≤ E := by
    rw [Finset.sum_mul]
    calc ∑ i ∈ s, (f i) ^ (2 / 3 : ℝ) * t ^ (1 / 3 : ℝ)
        ≤ ∑ i ∈ s, ((2 / 3 : ℝ) * f i + (1 / 3 : ℝ) * t) := Finset.sum_le_sum hpoint
      _ = (2 / 3 : ℝ) * (∑ i ∈ s, f i) + (1 / 3 : ℝ) * ((s.card : ℝ) * t) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 / 3 : ℝ) * E + (1 / 3 : ℝ) * (M * t) := by
          have h1 : (s.card : ℝ) * t ≤ M * t := mul_le_mul_of_nonneg_right hs ht.le
          linarith
      _ = E := by
          have : M * t = E := mul_div_cancel₀ E hM.ne'
          linarith
  have ht13 : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht _
  rw [← le_div_iff₀ ht13] at hsum_le
  have hdiv : E / t ^ (1 / 3 : ℝ) = E ^ (2 / 3 : ℝ) * M ^ (1 / 3 : ℝ) := by
    rw [show t = E / M from rfl, Real.div_rpow hE.le hM.le, div_div_eq_mul_div,
      div_eq_iff (Real.rpow_pos_of_pos hE _).ne']
    rw [mul_assoc, mul_comm (M ^ (1 / 3 : ℝ)), ← mul_assoc, ← Real.rpow_add hE]
    norm_num
  linarith

/-! ### Part 6: Embedding $Q_3$ from a $C_6$ in $H_{u, v}$ -/

private lemma hypercube3_copy_of_c6 {n : ℕ} (G : SimpleGraph (Fin n))
    (u v a₁ a₂ a₃ b₁ b₂ b₃ : Fin n)
    (hX : u ≠ b₁ ∧ u ≠ b₂ ∧ u ≠ b₃ ∧ b₁ ≠ b₂ ∧ b₂ ≠ b₃ ∧ b₁ ≠ b₃)
    (hY : v ≠ a₁ ∧ v ≠ a₂ ∧ v ≠ a₃ ∧ a₁ ≠ a₂ ∧ a₂ ≠ a₃ ∧ a₁ ≠ a₃)
    (hXY : ∀ x ∈ ({u, b₁, b₂, b₃} : Finset (Fin n)), ∀ y ∈ ({v, a₁, a₂, a₃} : Finset (Fin n)), x ≠ y)
    (hu : G.Adj u a₁ ∧ G.Adj u a₂ ∧ G.Adj u a₃)
    (hv : G.Adj b₁ v ∧ G.Adj b₂ v ∧ G.Adj b₃ v)
    (hC6 : G.Adj b₁ a₁ ∧ G.Adj b₂ a₁ ∧ G.Adj b₂ a₂ ∧ G.Adj b₃ a₂ ∧ G.Adj b₃ a₃ ∧ G.Adj b₁ a₃) :
    ¬ (hypercube 3).Free G := by
  intro hfree
  let f : (Fin 3 → Bool) → Fin n := fun w =>
    match w 0, w 1, w 2 with
    | false, false, false => u
    | true,  false, false => a₁
    | false, true,  false => a₂
    | false, false, true  => a₃
    | true,  false, true  => b₁
    | true,  true,  false => b₂
    | false, true,  true  => b₃
    | true,  true,  true  => v
  have hf_inj : Function.Injective f := by
    intro w₁ w₂ heq
    have hdisj : ∀ x ∈ ({u, b₁, b₂, b₃} : Finset (Fin n)),
        ∀ y ∈ ({v, a₁, a₂, a₃} : Finset (Fin n)), x ≠ y := hXY
    have h1 : ∀ i : Fin 3, w₁ i = w₂ i := by
      have h012 : w₁ 0 = w₂ 0 ∧ w₁ 1 = w₂ 1 ∧ w₁ 2 = w₂ 2 := by
        rcases h10 : w₁ 0 with _ | _ <;> rcases h11 : w₁ 1 with _ | _ <;>
          rcases h12 : w₁ 2 with _ | _ <;> rcases h20 : w₂ 0 with _ | _ <;>
          rcases h21 : w₂ 1 with _ | _ <;> rcases h22 : w₂ 2 with _ | _ <;>
          simp only [f, h10, h11, h12, h20, h21, h22] at heq <;>
          first
          | exact ⟨rfl, rfl, rfl⟩
          | exact absurd heq (by
              first
              | exact hX.1 | exact hX.1.symm | exact hX.2.1 | exact hX.2.1.symm
              | exact hX.2.2.1 | exact hX.2.2.1.symm | exact hX.2.2.2.1 | exact hX.2.2.2.1.symm
              | exact hX.2.2.2.2.1 | exact hX.2.2.2.2.1.symm | exact hX.2.2.2.2.2 | exact hX.2.2.2.2.2.symm
              | exact hY.1 | exact hY.1.symm | exact hY.2.1 | exact hY.2.1.symm
              | exact hY.2.2.1 | exact hY.2.2.1.symm | exact hY.2.2.2.1 | exact hY.2.2.2.1.symm
              | exact hY.2.2.2.2.1 | exact hY.2.2.2.2.1.symm | exact hY.2.2.2.2.2 | exact hY.2.2.2.2.2.symm
              | (refine hdisj _ ?_ _ ?_ <;> (simp; done))
              | (refine (hdisj _ ?_ _ ?_).symm <;> simp))
      intro i
      fin_cases i
      · exact h012.1
      · exact h012.2.1
      · exact h012.2.2
    funext i
    exact h1 i
  have hf_adj : ∀ {w₁ w₂ : Fin 3 → Bool}, (hypercube 3).Adj w₁ w₂ → G.Adj (f w₁) (f w₂) := by
    intro w₁ w₂ hadj
    have hcard : (Finset.univ.filter fun i : Fin 3 => w₁ i ≠ w₂ i).card = 1 := hadj
    have hcount : (if w₁ 0 ≠ w₂ 0 then 1 else 0) + (if w₁ 1 ≠ w₂ 1 then 1 else 0) +
        (if w₁ 2 ≠ w₂ 2 then 1 else 0) = 1 := by
      simpa [Finset.card_filter, Fin.sum_univ_three] using hcard
    rcases h10 : w₁ 0 with _ | _ <;> rcases h11 : w₁ 1 with _ | _ <;>
      rcases h12 : w₁ 2 with _ | _ <;> rcases h20 : w₂ 0 with _ | _ <;>
      rcases h21 : w₂ 1 with _ | _ <;> rcases h22 : w₂ 2 with _ | _ <;>
      simp only [h10, h11, h12, h20, h21, h22] at hcount <;>
      norm_num at hcount <;>
      simp only [f, h10, h11, h12, h20, h21, h22]
    all_goals
      first
      | exact hu.1 | exact hu.1.symm | exact hu.2.1 | exact hu.2.1.symm
      | exact hu.2.2 | exact hu.2.2.symm
      | exact hv.1 | exact hv.1.symm | exact hv.2.1 | exact hv.2.1.symm
      | exact hv.2.2 | exact hv.2.2.symm
      | exact hC6.1 | exact hC6.1.symm | exact hC6.2.1 | exact hC6.2.1.symm
      | exact hC6.2.2.1 | exact hC6.2.2.1.symm | exact hC6.2.2.2.1 | exact hC6.2.2.2.1.symm
      | exact hC6.2.2.2.2.1 | exact hC6.2.2.2.2.1.symm | exact hC6.2.2.2.2.2 | exact hC6.2.2.2.2.2.symm
  exact hfree ⟨⟨f, hf_adj⟩, hf_inj⟩

/-! ### Part 7: Main Upper Bound $\mathrm{ex}(n; Q_3) \le 200 n^{8/5}$ -/

private lemma rpow_eight_fifths_contra (e₁ e₂ k n : ℕ)
    (hn_r : (0 : ℝ) < (n : ℝ))
    (he₂_rpos : (0 : ℝ) < (e₂ : ℝ))
    (he₂_le_e₁ : (e₂ : ℝ) ≤ (e₁ : ℝ))
    (he₁_gt : 100 * (n : ℝ) ^ (8 / 5 : ℝ) < (e₁ : ℝ))
    (hn_35_gt : (1000 : ℝ) < (n : ℝ) ^ (3 / 5 : ℝ))
    (hk_gt : (e₁ : ℝ) < 4 * (k : ℝ) * (n : ℝ))
    (hk_ge_25000 : (25000 : ℝ) < (k : ℝ))
    (hmain : (e₂ : ℝ) * ((k : ℝ) - 1) ^ 2 ≤
      16 * (e₂ : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + 40 * (n : ℝ) * (e₂ : ℝ)) : False := by
  have hdiv_e₂ : ((k : ℝ) - 1) ^ 2 ≤
      16 * (e₂ : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + 40 * (n : ℝ) := by
    have he43 : (e₂ : ℝ) * (e₂ : ℝ) ^ (1 / 3 : ℝ) = (e₂ : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_one_add' he₂_rpos.le (by norm_num)]; norm_num
    have h1 : (e₂ : ℝ) * ((k : ℝ) - 1) ^ 2 ≤
        (e₂ : ℝ) * (16 * (e₂ : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + 40 * (n : ℝ)) := by
      calc (e₂ : ℝ) * ((k : ℝ) - 1) ^ 2
          ≤ 16 * (e₂ : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + 40 * (n : ℝ) * (e₂ : ℝ) := hmain
        _ = (e₂ : ℝ) * (16 * (e₂ : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + 40 * (n : ℝ)) := by
            rw [← he43]; ring
    exact le_of_mul_le_mul_left h1 he₂_rpos
  have h40n_le : 40 * (n : ℝ) ≤ (e₁ : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h64000 : 64000 * (n : ℝ) < (e₁ : ℝ) := by
      have hsplit : (n : ℝ) ^ (8 / 5 : ℝ) = (n : ℝ) ^ (3 / 5 : ℝ) * (n : ℝ) := by
        rw [← Real.rpow_add_one hn_r.ne']; norm_num
      rw [hsplit] at he₁_gt
      nlinarith
    have hcube : (40 * (n : ℝ)) ^ 3 ≤ ((e₁ : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((e₁ : ℝ) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (e₁ : ℝ)),
        ← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 3,
        ← Real.rpow_mul hn_r.le]
      norm_num
      nlinarith [sq_nonneg (n : ℝ)]
    have h2 : (0 : ℝ) ≤ (e₁ : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
    by_contra hlt'
    push Not at hlt'
    have := pow_lt_pow_left₀ hlt' h2 (by norm_num : 3 ≠ 0)
    linarith
  have hkm1_gt : (e₁ : ℝ) / (8 * (n : ℝ)) < (k : ℝ) - 1 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * (n : ℝ))]
    nlinarith
  have hsq_lt : ((e₁ : ℝ) / (8 * (n : ℝ))) ^ 2 < 17 * (e₁ : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : ((e₁ : ℝ) / (8 * (n : ℝ))) ^ 2 < ((k : ℝ) - 1) ^ 2 :=
      pow_lt_pow_left₀ hkm1_gt (by positivity) (by norm_num)
    have h2 : (e₂ : ℝ) ^ (1 / 3 : ℝ) ≤ (e₁ : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) he₂_le_e₁ (by norm_num)
    have h3 : 16 * (e₂ : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) ≤
        16 * (e₁ : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      have : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
      nlinarith
    linarith
  have hcube_lt : ((e₁ : ℝ) / (8 * (n : ℝ))) ^ 6 <
      (17 * (e₁ : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
    have h1 := pow_lt_pow_left₀ hsq_lt (by positivity) (by norm_num : 3 ≠ 0)
    simpa [← pow_mul] using h1
  have hrhs_eq : (17 * (e₁ : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 =
      4913 * (e₁ : ℝ) * (n : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((e₁ : ℝ) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (e₁ : ℝ)),
      ← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 3,
      ← Real.rpow_mul hn_r.le]
    norm_num
  have hlhs_eq : ((e₁ : ℝ) / (8 * (n : ℝ))) ^ 6 = (e₁ : ℝ) ^ 6 / (262144 * (n : ℝ) ^ 6) := by
    rw [div_pow, mul_pow]; norm_num
  rw [hlhs_eq, hrhs_eq, div_lt_iff₀ (by positivity : (0 : ℝ) < 262144 * (n : ℝ) ^ 6)] at hcube_lt
  have he₁_5_ub : (e₁ : ℝ) ^ 5 < 1287913472 * (n : ℝ) ^ 8 := by
    have he₁_pos : (0 : ℝ) < (e₁ : ℝ) := by linarith [Real.rpow_pos_of_pos hn_r (8 / 5 : ℝ)]
    have h1 : (e₁ : ℝ) * (e₁ : ℝ) ^ 5 < (e₁ : ℝ) * (1287913472 * (n : ℝ) ^ 8) := by
      calc (e₁ : ℝ) * (e₁ : ℝ) ^ 5 = (e₁ : ℝ) ^ 6 := by ring
        _ < 4913 * (e₁ : ℝ) * (n : ℝ) ^ 2 * (262144 * (n : ℝ) ^ 6) := hcube_lt
        _ = (e₁ : ℝ) * (1287913472 * (n : ℝ) ^ 8) := by ring
    exact lt_of_mul_lt_mul_left h1 he₁_pos.le
  have he₁_5_lb : 10000000000 * (n : ℝ) ^ 8 < (e₁ : ℝ) ^ 5 := by
    have h1 := pow_lt_pow_left₀ he₁_gt (by positivity) (by norm_num : 5 ≠ 0)
    have h2 : (100 * (n : ℝ) ^ (8 / 5 : ℝ)) ^ 5 = 10000000000 * (n : ℝ) ^ 8 := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (8 / 5 : ℝ)) 5,
        ← Real.rpow_mul hn_r.le]
      norm_num
    linarith
  have hn8_pos : (0 : ℝ) < (n : ℝ) ^ 8 := by positivity
  linarith

private lemma edge_bound_of_hypercube3_free (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree : (hypercube 3).Free G) :
    (G.edgeFinset.card : ℝ) ≤ 200 * (n : ℝ) ^ (8 / 5 : ℝ) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨X, hcut⟩ := exists_bipartite_cut G
  set Y := Finset.univ \ X
  set e₁ := bipEdges G.Adj X Y
  have hcut' : G.edgeFinset.card ≤ 2 * e₁ := hcut
  have he₁_gt : 100 * (n : ℝ) ^ (8 / 5 : ℝ) < (e₁ : ℝ) := by
    have : (G.edgeFinset.card : ℝ) ≤ 2 * (e₁ : ℝ) := by exact_mod_cast hcut'
    linarith
  have he₁_le_sq : e₁ ≤ n * n := by
    calc e₁ ≤ (X ×ˢ Y).card := Finset.card_filter_le _ _
      _ = X.card * Y.card := Finset.card_product _ _
      _ ≤ n * n := Nat.mul_le_mul (by simpa using Finset.card_le_univ X)
          (by simpa using Finset.card_le_univ Y)
  have hn_pos : 0 < n := by
    by_contra hc
    have hn0 : n = 0 := by omega
    subst hn0
    have he0 : e₁ = 0 := by omega
    rw [he0] at he₁_gt
    norm_num at he₁_gt
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_25_gt : (100 : ℝ) < (n : ℝ) ^ (2 / 5 : ℝ) := by
    have hsq : (e₁ : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
      have : (e₁ : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast he₁_le_sq
      simpa [Real.rpow_two, sq] using this
    have h1 : 100 * (n : ℝ) ^ (8 / 5 : ℝ) < (n : ℝ) ^ (2 : ℝ) := lt_of_lt_of_le he₁_gt hsq
    have hsplit : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (8 / 5 : ℝ) := by
      rw [← Real.rpow_add hn_r]; norm_num
    rw [hsplit] at h1
    have hpos85 : (0 : ℝ) < (n : ℝ) ^ (8 / 5 : ℝ) := Real.rpow_pos_of_pos hn_r _
    exact (mul_lt_mul_iff_left₀ hpos85).mp h1
  have hn_15_gt : (10 : ℝ) < (n : ℝ) ^ (1 / 5 : ℝ) := by
    have hsq : ((n : ℝ) ^ (1 / 5 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_r.le]; norm_num
    have hpos15 : 0 ≤ (n : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_nonneg hn_r.le _
    nlinarith
  have hn_35_gt : (1000 : ℝ) < (n : ℝ) ^ (3 / 5 : ℝ) := by
    have hcube : ((n : ℝ) ^ (1 / 5 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_r.le]; norm_num
    have h1 : (10 : ℝ) ^ 3 < ((n : ℝ) ^ (1 / 5 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hn_15_gt (by norm_num) (by norm_num)
    linarith
  -- Strip low-degree vertices from (X, Y)
  set d := e₁ / (4 * n)
  have hXY_card : X.card + Y.card = n := by
    have hpart : X ∪ Y = Finset.univ := by ext v; simp [Y]
    have hdisj : Disjoint X Y := Finset.disjoint_sdiff
    rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, Fintype.card_fin]
  have hd_strip : d * X.card + d * Y.card ≤ e₁ / 4 := by
    have h1 : d * X.card + d * Y.card = d * n := by rw [← mul_add, hXY_card]
    have h2 : d * (4 * n) ≤ e₁ := Nat.div_mul_le_self e₁ (4 * n)
    have h3 : 4 * (d * n) = d * (4 * n) := by ring
    omega
  have he₁_ge4 : 4 ≤ e₁ := by
    have h1 : (100 : ℝ) < (e₁ : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ (8 / 5 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hn_pos) (by norm_num)
      linarith
    have : (100 : ℕ) < e₁ := by exact_mod_cast h1
    omega
  obtain ⟨X', hX'sub, Y', hY'sub, _, he₂_pos, hdegX, hdegY⟩ :=
    exists_min_deg_bipartite G.Adj d d (X.card + Y.card) X Y le_rfl (by omega)
  set e₂ := bipEdges G.Adj X' Y'
  set k := d + 1
  have hk_gt : (e₁ : ℝ) < 4 * (k : ℝ) * (n : ℝ) := by
    have h1 : e₁ < 4 * k * n := by
      have := Nat.lt_div_mul_add (a := e₁) (b := 4 * n) (by omega)
      dsimp [k, d]; linarith
    exact_mod_cast h1
  have hk_ge_25000 : (25000 : ℝ) < (k : ℝ) := by
    have h1 : 100 * (n : ℝ) ^ (8 / 5 : ℝ) < 4 * (k : ℝ) * (n : ℝ) := lt_trans he₁_gt hk_gt
    have hsplit : (n : ℝ) ^ (8 / 5 : ℝ) = (n : ℝ) ^ (3 / 5 : ℝ) * (n : ℝ) := by
      rw [← Real.rpow_add_one hn_r.ne']; norm_num
    rw [hsplit] at h1
    have h2 : 25 * (n : ℝ) ^ (3 / 5 : ℝ) < (k : ℝ) := by nlinarith
    linarith
  -- Double count 3-paths: S = ∑ u ∈ X', ∑ v ∈ Y', e(H_{u, v})
  let degX' : Fin n → ℕ := fun x => (Y'.filter (G.Adj x)).card
  let degY' : Fin n → ℕ := fun y => (X'.filter (fun x => G.Adj x y)).card
  let Huv : Fin n → Fin n → ℕ := fun u v =>
    bipEdges G.Adj ((X'.filter (fun x => G.Adj x v)).erase u) ((Y'.filter (G.Adj u)).erase v)
  have hS_eq : ∑ u ∈ X', ∑ v ∈ Y', Huv u v =
      ∑ p ∈ (X' ×ˢ Y').filter (fun p => G.Adj p.1 p.2), (degY' p.2 - 1) * (degX' p.1 - 1) := by
    have h1 : ∀ u ∈ X', ∀ v ∈ Y',
        Huv u v = ∑ p ∈ (X' ×ˢ Y').filter (fun p => G.Adj p.1 p.2),
          if (p.1 ≠ u ∧ G.Adj p.1 v) ∧ (p.2 ≠ v ∧ G.Adj u p.2) then 1 else 0 := by
      intro u _ v _
      dsimp [Huv, bipEdges]
      rw [Finset.card_filter, Finset.sum_filter]
      have hsub : ((X'.filter (fun x => G.Adj x v)).erase u) ×ˢ ((Y'.filter (G.Adj u)).erase v) ⊆
          X' ×ˢ Y' :=
        Finset.product_subset_product
          ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
          ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        have h1' : p.1 ≠ u ∧ G.Adj p.1 v :=
          ⟨(Finset.mem_erase.mp hp1).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hp1).2).2⟩
        have h2' : p.2 ≠ v ∧ G.Adj u p.2 :=
          ⟨(Finset.mem_erase.mp hp2).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hp2).2).2⟩
        simp [h1', h2']
      · intro p hp hnot
        by_cases hadj : G.Adj p.1 p.2
        · simp only [hadj, ↓reduceIte]
          split_ifs with hc
          · exfalso; apply hnot
            obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
            exact Finset.mem_product.mpr
              ⟨Finset.mem_erase.mpr ⟨hc.1.1, Finset.mem_filter.mpr ⟨hp1, hc.1.2⟩⟩,
               Finset.mem_erase.mpr ⟨hc.2.1, Finset.mem_filter.mpr ⟨hp2, hc.2.2⟩⟩⟩
          · rfl
        · simp [hadj]
    calc ∑ u ∈ X', ∑ v ∈ Y', Huv u v
        = ∑ u ∈ X', ∑ v ∈ Y', ∑ p ∈ (X' ×ˢ Y').filter (fun p => G.Adj p.1 p.2),
            if (p.1 ≠ u ∧ G.Adj p.1 v) ∧ (p.2 ≠ v ∧ G.Adj u p.2) then 1 else 0 := by
          refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => h1 u hu v hv
      _ = ∑ p ∈ (X' ×ˢ Y').filter (fun p => G.Adj p.1 p.2),
            ∑ u ∈ X', ∑ v ∈ Y',
              if (p.1 ≠ u ∧ G.Adj p.1 v) ∧ (p.2 ≠ v ∧ G.Adj u p.2) then 1 else 0 := by
          trans ∑ u ∈ X', ∑ p ∈ (X' ×ˢ Y').filter (fun p => G.Adj p.1 p.2), ∑ v ∈ Y',
              if (p.1 ≠ u ∧ G.Adj p.1 v) ∧ (p.2 ≠ v ∧ G.Adj u p.2) then 1 else 0
          · refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ p ∈ (X' ×ˢ Y').filter (fun p => G.Adj p.1 p.2), (degY' p.2 - 1) * (degX' p.1 - 1) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpX : p.1 ∈ X' := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          have hpY : p.2 ∈ Y' := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
          have hpadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
          have hfactor : ∑ u ∈ X', ∑ v ∈ Y',
              (if (p.1 ≠ u ∧ G.Adj p.1 v) ∧ (p.2 ≠ v ∧ G.Adj u p.2) then 1 else 0) =
              (∑ u ∈ X', if u ≠ p.1 ∧ G.Adj u p.2 then 1 else 0) *
              (∑ v ∈ Y', if v ≠ p.2 ∧ G.Adj p.1 v then 1 else 0) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hu : u ≠ p.1 ∧ G.Adj u p.2 <;> by_cases hv : v ≠ p.2 ∧ G.Adj p.1 v <;>
              simp [hu, hv, ne_comm] <;> tauto
          rw [hfactor]
          have hU : (∑ u ∈ X', if u ≠ p.1 ∧ G.Adj u p.2 then 1 else 0) = degY' p.2 - 1 := by
            rw [← Finset.card_filter]
            have : X'.filter (fun u => u ≠ p.1 ∧ G.Adj u p.2) =
                (X'.filter (fun u => G.Adj u p.2)).erase p.1 := by
              ext u; simp [and_left_comm]
            rw [this, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hpX, hpadj⟩)]
          have hV : (∑ v ∈ Y', if v ≠ p.2 ∧ G.Adj p.1 v then 1 else 0) = degX' p.1 - 1 := by
            rw [← Finset.card_filter]
            have : Y'.filter (fun v => v ≠ p.2 ∧ G.Adj p.1 v) =
                (Y'.filter (G.Adj p.1)).erase p.2 := by
              ext v; simp [and_left_comm]
            rw [this, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hpY, hpadj⟩)]
          rw [hU, hV]
  -- Lower bound on S
  have hS_lb : e₂ * (k - 1) ^ 2 ≤ ∑ u ∈ X', ∑ v ∈ Y', Huv u v := by
    rw [hS_eq]
    calc e₂ * (k - 1) ^ 2
        = ∑ _p ∈ (X' ×ˢ Y').filter (fun p => G.Adj p.1 p.2), (k - 1) * (k - 1) := by
          simp [e₂, bipEdges, sq]
      _ ≤ ∑ p ∈ (X' ×ˢ Y').filter (fun p => G.Adj p.1 p.2), (degY' p.2 - 1) * (degX' p.1 - 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpX : p.1 ∈ X' := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          have hpY : p.2 ∈ Y' := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
          have h1 : k ≤ degX' p.1 := hdegX p.1 hpX
          have h2 : k ≤ degY' p.2 := hdegY p.2 hpY
          exact Nat.mul_le_mul (by omega) (by omega)
  -- Upper bound on each Huv u v via C₆-free bound
  have hHuv_ub : ∀ u ∈ X', ∀ v ∈ Y',
      (Huv u v : ℝ) ≤
        16 * ((degY' v : ℝ) * (degX' u : ℝ)) ^ (2 / 3 : ℝ) +
          40 * ((degY' v : ℝ) + (degX' u : ℝ)) := by
    intro u hu v hv
    set Bv := (X'.filter (fun x => G.Adj x v)).erase u
    set Au := (Y'.filter (G.Adj u)).erase v
    have hnoC6 : ∀ b₁ ∈ Bv, ∀ b₂ ∈ Bv, ∀ b₃ ∈ Bv, ∀ a₁ ∈ Au, ∀ a₂ ∈ Au, ∀ a₃ ∈ Au,
        b₁ ≠ b₂ → b₂ ≠ b₃ → b₁ ≠ b₃ → a₁ ≠ a₂ → a₂ ≠ a₃ → a₁ ≠ a₃ →
        G.Adj b₁ a₁ → G.Adj b₂ a₁ → G.Adj b₂ a₂ → G.Adj b₃ a₂ → G.Adj b₃ a₃ → G.Adj b₁ a₃ →
        False := by
      intro b₁ hb₁ b₂ hb₂ b₃ hb₃ a₁ ha₁ a₂ ha₂ a₃ ha₃ hb12 hb23 hb13 ha12 ha23 ha13
        h11 h21 h22 h32 h33 h13
      have hX_mem : ∀ x ∈ ({u, b₁, b₂, b₃} : Finset (Fin n)), x ∈ X := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hX'sub hu
        · exact hX'sub (Finset.mem_filter.mp (Finset.mem_erase.mp hb₁).2).1
        · exact hX'sub (Finset.mem_filter.mp (Finset.mem_erase.mp hb₂).2).1
        · exact hX'sub (Finset.mem_filter.mp (Finset.mem_erase.mp hb₃).2).1
      have hY_mem : ∀ y ∈ ({v, a₁, a₂, a₃} : Finset (Fin n)), y ∈ Y := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact hY'sub hv
        · exact hY'sub (Finset.mem_filter.mp (Finset.mem_erase.mp ha₁).2).1
        · exact hY'sub (Finset.mem_filter.mp (Finset.mem_erase.mp ha₂).2).1
        · exact hY'sub (Finset.mem_filter.mp (Finset.mem_erase.mp ha₃).2).1
      exact hypercube3_copy_of_c6 G u v a₁ a₂ a₃ b₁ b₂ b₃
        ⟨(Finset.mem_erase.mp hb₁).1.symm, (Finset.mem_erase.mp hb₂).1.symm,
         (Finset.mem_erase.mp hb₃).1.symm, hb12, hb23, hb13⟩
        ⟨(Finset.mem_erase.mp ha₁).1.symm, (Finset.mem_erase.mp ha₂).1.symm,
         (Finset.mem_erase.mp ha₃).1.symm, ha12, ha23, ha13⟩
        (fun x hx y hy hxy =>
          (Finset.mem_sdiff.mp (hY_mem y hy)).2 (hxy ▸ hX_mem x hx))
        ⟨(Finset.mem_filter.mp (Finset.mem_erase.mp ha₁).2).2,
         (Finset.mem_filter.mp (Finset.mem_erase.mp ha₂).2).2,
         (Finset.mem_filter.mp (Finset.mem_erase.mp ha₃).2).2⟩
        ⟨(Finset.mem_filter.mp (Finset.mem_erase.mp hb₁).2).2,
         (Finset.mem_filter.mp (Finset.mem_erase.mp hb₂).2).2,
         (Finset.mem_filter.mp (Finset.mem_erase.mp hb₃).2).2⟩
        ⟨h11, h21, h22, h32, h33, h13⟩ hfree
    have hbound := c6_free_bipartite_bound G.Adj Bv Au hnoC6
    have hBv_le : (Bv.card : ℝ) ≤ (degY' v : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.erase_subset u _)
    have hAu_le : (Au.card : ℝ) ≤ (degX' u : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.erase_subset v _)
    have hmul_le : ((Bv.card : ℝ) * (Au.card : ℝ)) ^ (2 / 3 : ℝ) ≤
        ((degY' v : ℝ) * (degX' u : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity)
        (mul_le_mul hBv_le hAu_le (by positivity) (by positivity)) (by norm_num)
    linarith
  -- Sum the upper bound over u ∈ X', v ∈ Y'
  have hsum_degX' : ∑ u ∈ X', (degX' u : ℝ) = (e₂ : ℝ) := by
    have : ∑ u ∈ X', degX' u = e₂ := (bipEdges_eq_sum_left G.Adj X' Y').symm
    exact_mod_cast this
  have hsum_degY' : ∑ v ∈ Y', (degY' v : ℝ) = (e₂ : ℝ) := by
    have : ∑ v ∈ Y', degY' v = e₂ := (bipEdges_eq_sum_right G.Adj X' Y').symm
    exact_mod_cast this
  have he₂_rpos : (0 : ℝ) < (e₂ : ℝ) := by exact_mod_cast he₂_pos
  have hX'_card_le : (X'.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_card hX'sub).trans (by omega : X.card ≤ n)
  have hY'_card_le : (Y'.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_card hY'sub).trans (by omega : Y.card ≤ n)
  have hsum_X23 : ∑ u ∈ X', (degX' u : ℝ) ^ (2 / 3 : ℝ) ≤ (e₂ : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
    rpow_two_thirds_sum_le X' (fun u => (degX' u : ℝ)) (fun _ _ => by positivity)
      (n : ℝ) hn_r hX'_card_le (e₂ : ℝ) he₂_rpos hsum_degX'.le
  have hsum_Y23 : ∑ v ∈ Y', (degY' v : ℝ) ^ (2 / 3 : ℝ) ≤ (e₂ : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
    rpow_two_thirds_sum_le Y' (fun v => (degY' v : ℝ)) (fun _ _ => by positivity)
      (n : ℝ) hn_r hY'_card_le (e₂ : ℝ) he₂_rpos hsum_degY'.le
  have hS_ub : (∑ u ∈ X', ∑ v ∈ Y', (Huv u v : ℝ)) ≤
      16 * (e₂ : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + 40 * (n : ℝ) * (e₂ : ℝ) := by
    calc ∑ u ∈ X', ∑ v ∈ Y', (Huv u v : ℝ)
        ≤ ∑ u ∈ X', ∑ v ∈ Y',
            (16 * ((degY' v : ℝ) * (degX' u : ℝ)) ^ (2 / 3 : ℝ) +
              40 * ((degY' v : ℝ) + (degX' u : ℝ))) :=
          Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hHuv_ub u hu v hv
      _ = 16 * (∑ u ∈ X', (degX' u : ℝ) ^ (2 / 3 : ℝ)) * (∑ v ∈ Y', (degY' v : ℝ) ^ (2 / 3 : ℝ)) +
            40 * ((X'.card : ℝ) * (e₂ : ℝ) + (Y'.card : ℝ) * (e₂ : ℝ)) := by
          have h1 : ∀ u ∈ X', ∑ v ∈ Y',
              (16 * ((degY' v : ℝ) * (degX' u : ℝ)) ^ (2 / 3 : ℝ) +
                40 * ((degY' v : ℝ) + (degX' u : ℝ))) =
              16 * (degX' u : ℝ) ^ (2 / 3 : ℝ) * (∑ v ∈ Y', (degY' v : ℝ) ^ (2 / 3 : ℝ)) +
                40 * ((e₂ : ℝ) + (Y'.card : ℝ) * (degX' u : ℝ)) := by
            intro u _
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              Finset.sum_add_distrib, hsum_degY', Finset.sum_const, nsmul_eq_mul]
            congr 1
            rw [mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Real.mul_rpow (by positivity) (by positivity), mul_comm]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum, hsum_degX']
      _ ≤ 16 * ((e₂ : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) *
            ((e₂ : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) +
            40 * (n : ℝ) * (e₂ : ℝ) := by
          have hprod : (∑ u ∈ X', (degX' u : ℝ) ^ (2 / 3 : ℝ)) *
              (∑ v ∈ Y', (degY' v : ℝ) ^ (2 / 3 : ℝ)) ≤
              ((e₂ : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) *
              ((e₂ : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) :=
            mul_le_mul hsum_X23 hsum_Y23 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          have hXY_le : (X'.card : ℝ) + (Y'.card : ℝ) ≤ (n : ℝ) := by
            have h1 : X'.card + Y'.card ≤ n := by
              have := Finset.card_le_card hX'sub
              have := Finset.card_le_card hY'sub
              omega
            exact_mod_cast h1
          have hlin : (X'.card : ℝ) * (e₂ : ℝ) + (Y'.card : ℝ) * (e₂ : ℝ) ≤ (n : ℝ) * (e₂ : ℝ) := by
            rw [← add_mul]
            exact mul_le_mul_of_nonneg_right hXY_le he₂_rpos.le
          linarith
      _ = 16 * (e₂ : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + 40 * (n : ℝ) * (e₂ : ℝ) := by
          have he43 : (e₂ : ℝ) ^ (2 / 3 : ℝ) * (e₂ : ℝ) ^ (2 / 3 : ℝ) = (e₂ : ℝ) ^ (4 / 3 : ℝ) := by
            rw [← Real.rpow_add he₂_rpos]; norm_num
          have hn23 : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_add hn_r]; norm_num
          rw [show 16 * ((e₂ : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) *
                ((e₂ : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) =
              16 * ((e₂ : ℝ) ^ (2 / 3 : ℝ) * (e₂ : ℝ) ^ (2 / 3 : ℝ)) *
                ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) by ring, he43, hn23]
  have hS_lb_r : (e₂ : ℝ) * ((k : ℝ) - 1) ^ 2 ≤ ∑ u ∈ X', ∑ v ∈ Y', (Huv u v : ℝ) := by
    have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le d)
    have hcast : ((e₂ * (k - 1) ^ 2 : ℕ) : ℝ) = (e₂ : ℝ) * ((k : ℝ) - 1) ^ 2 := by
      push_cast [Nat.cast_sub hk1]; ring
    have hsum_cast : ((∑ u ∈ X', ∑ v ∈ Y', Huv u v : ℕ) : ℝ) = ∑ u ∈ X', ∑ v ∈ Y', (Huv u v : ℝ) := by
      simp only [Nat.cast_sum]
    rw [← hcast, ← hsum_cast]
    exact Nat.cast_le.mpr hS_lb
  have he₂_le_e₁ : (e₂ : ℝ) ≤ (e₁ : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.product_subset_product hX'sub hY'sub)))
  exact rpow_eight_fifths_contra e₁ e₂ k n hn_r he₂_rpos he₂_le_e₁ he₁_gt hn_35_gt hk_gt hk_ge_25000
    (hS_lb_r.trans hS_ub)

end Proof

/--
Erdős and Simonovits [ErSi70] proved that $\mathrm{ex}(n;Q_3)\ll n^{8/5}$.
-/
theorem erdos_576.variants.upper_bound :
    (fun n : ℕ => (extremalNumber n (hypercube 3) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (8 / 5 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨200, Filter.Eventually.of_forall fun n => ?_⟩
  have hle : extremalNumber n (hypercube 3) ≤ ⌊200 * (n : ℝ) ^ (8 / 5 : ℝ)⌋₊ := by
    have hle' : extremalNumber (Fintype.card (Fin n)) (hypercube 3) ≤
        ⌊200 * (n : ℝ) ^ (8 / 5 : ℝ)⌋₊ := by
      rw [SimpleGraph.extremalNumber_le_iff]
      intro G _ hfree
      exact Nat.le_floor (edge_bound_of_hypercube3_free n G hfree)
    simpa [Fintype.card_fin] using hle'
  have hreal : (extremalNumber n (hypercube 3) : ℝ) ≤ 200 * (n : ℝ) ^ (8 / 5 : ℝ) := by
    calc (extremalNumber n (hypercube 3) : ℝ)
        ≤ (⌊200 * (n : ℝ) ^ (8 / 5 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hle
      _ ≤ 200 * (n : ℝ) ^ (8 / 5 : ℝ) := Nat.floor_le (by positivity)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hreal

end Erdos576
