import Specification
namespace P268
open SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem single_edges (h : SingleCycle G) : Nat.card G.edgeSet = n := by
  obtain ⟨connected,v,c,hc,uniq⟩ := h
  have len : 3 ≤ c.length := hc.three_le_length
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil c.edges (by
    intro emp
    have l := c.length_edges
    rw [emp,List.length_nil] at l
    omega)
  obtain ⟨i,j⟩ := e
  have mem := c.edges_subset_edgeSet he
  have nb : ¬ G.IsBridge s(i,j) :=
    fun hb => (isBridge_iff_forall_cycle_notMem mem).mp hb c hc he
  have tree : (G.deleteEdges {s(i,j)}).IsTree := by
    refine ⟨connected.connected_delete_edge_of_not_isBridge nb, ?_⟩
    intro w p hp
    have inc : ∀ f ∈ p.edges, f ∈ G.edgeSet :=
      fun f hf => edgeSet_mono (deleteEdges_le _) (p.edges_subset_edgeSet hf)
    have bad := (uniq w (p.transfer G inc) (hp.transfer inc) _).mpr he
    rw [Walk.edges_transfer] at bad
    have fail := p.edges_subset_edgeSet bad
    rw [edgeSet_deleteEdges] at fail
    exact fail.2 rfl
  have H := (isTree_iff_connected_and_card.mp tree).2
  rw [edgeSet_deleteEdges, Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_add_one mem] at H
  simpa [Nat.card_coe_set_eq] using H

theorem degree_total (h : SingleCycle G) :
    ∑ v, Nat.card (G.neighborSet v) = 2*n := by
  classical
  have ne := single_edges h
  rw [Nat.card_eq_fintype_card] at ne
  have result := G.sum_degrees_eq_twice_card_edges
  rw [SimpleGraph.edgeFinset, Set.toFinset_card, ne] at result
  simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] using result

theorem grow_step (hc : G.Connected) (L : List (Fin n)) (hL : L ≠ [])
    (miss : ¬∀ v, v ∈ L) : ∃ a ∈ L, ∃ b ∉ L, G.Adj a b := by
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil L hL
  by_contra! none
  apply miss
  intro v
  obtain ⟨walk⟩ := hc w v
  clear hc
  induction walk with
  | nil => exact hw
  | @cons x y z e p ih =>
    apply ih
    by_contra bad
    exact none x hw y bad e

end P268
