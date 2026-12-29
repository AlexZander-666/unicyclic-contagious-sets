import Specification
namespace P268
open SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem common_edge (hc : G.Connected) (he : Nat.card G.edgeSet = n)
    {v w : Fin n} {p : G.Walk v v} {q : G.Walk w w} (hp : p.IsCycle) (hq : q.IsCycle)
    {e : Sym2 (Fin n)} (mem : e ∈ p.edges) : e ∈ q.edges := by
  obtain ⟨i,j⟩ := e
  have ing := p.edges_subset_edgeSet mem
  have nb : ¬ G.IsBridge s(i,j) :=
    fun hb => (isBridge_iff_forall_cycle_notMem ing).mp hb p hp mem
  have tree : (G.deleteEdges {s(i,j)}).IsTree := by
    apply isTree_iff_connected_and_card.mpr
    refine ⟨hc.connected_delete_edge_of_not_isBridge nb,?_⟩
    rw [edgeSet_deleteEdges,Nat.card_coe_set_eq,Set.ncard_sdiff_singleton_add_one ing]
    simpa [Nat.card_coe_set_eq] using he
  by_contra no
  have all : ∀ f ∈ q.edges, f ∈ (G.deleteEdges {s(i,j)}).edgeSet := by
    rw [edgeSet_deleteEdges]
    intro f hf
    exact ⟨q.edges_subset_edgeSet hf, by intro eq; change f = s(i,j) at eq; subst f; exact no hf⟩
  exact tree.isAcyclic _ (hq.transfer all)

theorem single_of_count (hc : G.Connected) (he : Nat.card G.edgeSet = n) :
    SingleCycle G := by
  have cyc : ¬G.IsAcyclic := by
    intro ac
    have bad := (isTree_iff_connected_and_card.mp (show G.IsTree from ⟨hc,ac⟩)).2
    simp [he] at bad
  unfold IsAcyclic at cyc
  push Not at cyc
  obtain ⟨v,p,hp⟩ := cyc
  exact ⟨hc,v,p,hp,fun _ _ hq _ => ⟨common_edge hc he hq hp,common_edge hc he hp hq⟩⟩
end P268
