import Closure
import Characterization
namespace P268
open SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {ρ : ℝ} {n d : ℕ}

omit [Fintype V] in
theorem iso_lower {H : SimpleGraph (Fin n)} (f : H ≃g G)
    (B : Fin d → V → Prop) (disj : ∀ i k v, B i v → B k v → i = k)
    (valid : ∀ i, Barrier G.Adj (fun v => thresh ρ (Nat.card (G.neighborSet v))) (B i)) :
    ∀ j, Can ρ H j → d ≤ j := by
  classical
  rintro j ⟨S,nd,len,win⟩
  have bar (i : Fin d) : Barrier H.Adj (demand ρ H) (fun u => B i (f u)) := by
    obtain ⟨⟨v,hv⟩,bad⟩ := valid i
    refine ⟨⟨f.symm v,by simpa using hv⟩,?_⟩
    rintro a ha ⟨L,nodup,size,act⟩
    apply bad _ ha
    refine ⟨L.map f, nodup.map f.injective, ?_, ?_⟩
    · rw [List.length_map,size]
      exact congrArg (thresh ρ) (Nat.card_congr (f.mapNeighborSet a))
    · intro w hw
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
      exact ⟨f.map_rel_iff.mpr (act u hu).1,(act u hu).2⟩
  choose w mem hit using fun i => mustHit (bar i) win
  have inj : Function.Injective w := by
    intro i k eq
    exact disj i k _ (hit i) (by rw [eq]; exact hit k)
  have num := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=S.toFinset) w
    (fun i _ => List.mem_toFinset.mpr (mem i)) inj.injOn
  rw [Finset.card_univ,Fintype.card_fin,List.toFinset_card_of_nodup nd] at num
  exact num.trans len

theorem transfer_cycle (size : Fintype.card V = n) (hc : G.Connected)
    (he : Nat.card G.edgeSet = n) (B : Fin d → V → Prop)
    (disj : ∀ i k v, B i v → B k v → i = k)
    (valid : ∀ i, Barrier G.Adj (fun v => thresh ρ (Nat.card (G.neighborSet v))) (B i)) :
    ∃ H : SimpleGraph (Fin n), SingleCycle H ∧ ∀ j, Can ρ H j → d ≤ j := by
  let f := Iso.comap (Fintype.equivFinOfCardEq size).symm G
  exact ⟨_, single_of_count (f.connected_iff.mpr hc)
    ((Nat.card_congr f.mapEdgeSet).trans he),iso_lower f B disj valid⟩

theorem transfer_tree (size : Fintype.card V = n) (hc : G.Connected)
    (he : Nat.card G.edgeSet + 1 = n) (B : Fin d → V → Prop)
    (disj : ∀ i k v, B i v → B k v → i = k)
    (valid : ∀ i, Barrier G.Adj (fun v => thresh ρ (Nat.card (G.neighborSet v))) (B i)) :
    ∃ H : SimpleGraph (Fin n), H.IsTree ∧ ∀ j, Can ρ H j → d ≤ j := by
  let f := Iso.comap (Fintype.equivFinOfCardEq size).symm G
  have ht : G.IsTree := isTree_iff_connected_and_card.mpr ⟨hc,by simpa [size] using he⟩
  exact ⟨_, f.isTree_iff.mpr ht, iso_lower f B disj valid⟩
end P268
