import Closure
import Characterization

/-! High-ratio and small-order examples for the tree and unicyclic bounds. -/
namespace P268
open SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)} {ρ : ℝ} {j : ℕ}

/-- A cycle of order at least three has exactly one edge per vertex on average. -/
theorem cycle_count (hn : 3 ≤ n) : Nat.card (cycleGraph n).edgeSet = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hh := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hh
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  omega

/-- The standard cycle supplies an example for every order. -/
theorem cycle_single (hn : 3 ≤ n) : SingleCycle (cycleGraph n) := by
  have : NeZero n := ⟨by omega⟩
  exact single_of_count ⟨cycleGraph_preconnected⟩ (cycle_count hn)

/-- The connected path omits at least the edge between the two endpoints of the cycle. -/
theorem path_tree (hn : 3 ≤ n) : (pathGraph n).IsTree := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hc := pathGraph_connected (m + 2)
  have lt : pathGraph (m + 3) < cycleGraph (m + 3) := by
    refine lt_of_le_not_ge pathGraph_le_cycleGraph ?_
    intro le
    have last : (cycleGraph (m + 3)).Adj 0 (Fin.last (m + 2)) := by simp [cycleGraph_adj]
    have bad := pathGraph_adj.mp (le last)
    simp only [Fin.val_zero, Fin.val_last] at bad
    omega
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_fin]
  conv_rhs => rw [← cycle_count (show 3 ≤ m + 3 by omega)]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, ← edgeFinset_card]
  exact Finset.card_lt_card (edgeFinset_strict_mono lt)

/-- In a graph of maximum degree at most two, high ratios require every neighbor. -/
theorem high_neighbors [DecidableRel G.Adj] (hρ : 0 < ρ) (h1 : ρ ≤ 1)
    (hx : param ρ = 0) (hd : ∀ v, G.degree v ≤ 2)
    {v w : Fin n} (e : G.Adj v w) {A : Fin n → Prop}
    (he : Enough G.Adj (demand ρ G) v A) : A w := by
  classical
  have de : demand ρ G v = G.degree v := by
    rw [demand_eq]
    have pos := e.degree_pos_left
    have le := hd v
    rcases (show G.degree v = 1 ∨ G.degree v = 2 by omega) with h | h
    · rw [h, thresh_one hρ h1]
    · rw [h, thresh_two_high hρ h1 hx]
  have card := (enough_card _ _ _ (G := G)).mp he
  rw [de, ← G.card_neighborFinset_eq_degree] at card
  exact Finset.card_filter_eq_iff.mp (le_antisymm (Finset.card_filter_le _ _) card)
    w ((G.mem_neighborFinset v w).mpr e)

/-- Both endpoints cannot wait for the other, even in the synchronous process. -/
theorem high_cover [DecidableRel G.Adj] (hρ : 0 < ρ) (h1 : ρ ≤ 1)
    (hx : param ρ = 0) (hd : ∀ v, G.degree v ≤ 2)
    {S : List (Fin n)} (hw : Wins G.Adj (demand ρ G) S) {u v : Fin n}
    (e : G.Adj u v) : u ∈ S ∨ v ∈ S := by
  by_contra! miss
  let A := fun w ↦ w ≠ u ∧ w ≠ v
  have inc : ∀ w ∈ S, A w := fun w hw ↦
    ⟨fun eq ↦ miss.1 (eq ▸ hw), fun eq ↦ miss.2 (eq ▸ hw)⟩
  have cl : Closed G.Adj (demand ρ G) A := by
    intro w he
    constructor
    · rintro rfl
      exact (high_neighbors hρ h1 hx hd e he).2 rfl
    · rintro rfl
      exact (high_neighbors hρ h1 hx hd e.symm he).1 rfl
  exact (wins_closed.mp hw A inc cl u).1 rfl

/-- Counting edges incident to seeds works for paths and for odd and even cycles. -/
theorem high_count [DecidableRel G.Adj] (hρ : 0 < ρ) (h1 : ρ ≤ 1)
    (hx : param ρ = 0) (hd : ∀ v, G.degree v ≤ 2)
    (hj : Can ρ G j) : Nat.card G.edgeSet ≤ j * 2 := by
  obtain ⟨S, nd, le, hw⟩ := hj
  have sub : G.edgeFinset ⊆ S.toFinset.biUnion (fun v ↦ G.incidenceFinset v) := by
    rintro ⟨u,v⟩ mem
    change s(u,v) ∈ G.edgeFinset at mem
    change s(u,v) ∈ _
    have e : G.Adj u v := mem_edgeFinset.mp mem
    apply Finset.mem_biUnion.mpr
    rcases high_cover hρ h1 hx hd hw e with hu | hv
    · exact ⟨u, List.mem_toFinset.mpr hu, by simp [e]⟩
    · exact ⟨v, List.mem_toFinset.mpr hv, by simp [mk'_mem_incidenceSet_iff, e]⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  calc
    _ ≤ (S.toFinset.biUnion (fun v ↦ G.incidenceFinset v)).card := Finset.card_le_card sub
    _ ≤ ∑ v ∈ S.toFinset, (G.incidenceFinset v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S.toFinset, 2 :=
      Finset.sum_le_sum fun v _ ↦ by rw [card_incidenceFinset_eq_degree]; exact hd v
    _ ≤ j * 2 := by
      rw [Finset.sum_const, smul_eq_mul, List.toFinset_card_of_nodup nd]
      exact Nat.mul_le_mul_right _ le

/-- Degree bound for both standard examples. -/
theorem example_degree [DecidableRel G.Adj] (hn : 3 ≤ n) (le : G ≤ cycleGraph n)
    (v : Fin n) : G.degree v ≤ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (G.degree_le_of_le le).trans (le_of_eq cycleGraph_degree_three_le)

/-- The cycle forces at least the ceiling of half its order. -/
theorem high_cycle (hn : 3 ≤ n) (hρ : 0 < ρ) (h1 : ρ ≤ 1) (hx : param ρ = 0) :
    ∃ G : SimpleGraph (Fin n), SingleCycle G ∧ ∀ j, Can ρ G j → (n + 1) / 2 ≤ j := by
  refine ⟨cycleGraph n, cycle_single hn, ?_⟩
  intro j hj
  have h := high_count hρ h1 hx (example_degree hn le_rfl) hj
  rw [cycle_count hn] at h
  omega

/-- The path forces at least the floor of half its order. -/
theorem high_tree (hn : 3 ≤ n) (hρ : 0 < ρ) (h1 : ρ ≤ 1) (hx : param ρ = 0) :
    ∃ G : SimpleGraph (Fin n), G.IsTree ∧ ∀ j, Can ρ G j → n / 2 ≤ j := by
  classical
  refine ⟨pathGraph n, path_tree hn, ?_⟩
  intro j hj
  have h := high_count hρ h1 hx (example_degree hn pathGraph_le_cycleGraph) hj
  have e := (isTree_iff_connected_and_card.mp (path_tree hn)).2
  rw [Nat.card_fin] at e
  omega

/-- No connected graph of order at least two can start from the empty seed set. -/
theorem connected_needs_seed (hn : 2 ≤ n) (hρ : 0 < ρ) (hc : G.Connected)
    (hj : Can ρ G j) : 1 ≤ j := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨S, le, win⟩ := can_closed.mp hj
  by_contra! small
  have nil : S = [] := List.length_eq_zero_iff.mp (by omega)
  have cl : Closed G.Adj (demand ρ G) (fun _ ↦ False) := by
    intro v hv
    have h := (enough_card _ _ _ (G := G)).mp hv
    have pos := thresh_pos hρ (hc.preconnected.degree_pos_of_nontrivial v)
    simp [demand_eq] at h
    omega
  exact win _ (by simp [nil]) cl 0

/-- The small-order lower bound for unicyclic graphs at every positive ratio. -/
theorem one_cycle (hn : 3 ≤ n) (hρ : 0 < ρ) :
    ∃ G : SimpleGraph (Fin n), SingleCycle G ∧ ∀ j, Can ρ G j → 1 ≤ j :=
  ⟨cycleGraph n, cycle_single hn, fun _ ↦
    connected_needs_seed (by omega) hρ (cycle_single hn).1⟩

/-- The small-order lower bound for trees at every positive ratio. -/
theorem one_tree (hn : 3 ≤ n) (hρ : 0 < ρ) :
    ∃ G : SimpleGraph (Fin n), G.IsTree ∧ ∀ j, Can ρ G j → 1 ≤ j :=
  ⟨pathGraph n, path_tree hn, fun _ ↦
    connected_needs_seed (by omega) hρ (path_tree hn).connected⟩

end P268
