import Specification
import Threshold
namespace P268
variable {V : Type} {adj : V → V → Prop} {t : V → ℕ} {S : List V}

def Closed (adj : V → V → Prop) (t : V → ℕ) (A : V → Prop) : Prop :=
  ∀ v, Enough adj t v A → A v

theorem supportRound {L : List V}
    (h : ∀ v ∈ L, ∃ i, Active adj t S i v) :
    ∃ i, ∀ v ∈ L, Active adj t S i v := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons v L ih =>
    obtain ⟨i, hv⟩ := h v (by simp)
    obtain ⟨j, rest⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    refine ⟨max i j, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | mem
    · exact later hv (le_max_left _ _)
    · exact later (rest u mem) (le_max_right _ _)

theorem wins_closed [Fintype V] :
    Wins adj t S ↔ ∀ A, (∀ v ∈ S, A v) → Closed adj t A → ∀ v, A v := by
  constructor
  · rintro ⟨T,h⟩ A hs ha
    have incl (i : ℕ) : ∀ v, Active adj t S i v → A v := by
      induction i with
      | zero => exact hs
      | succ i ih =>
        intro v hv
        rcases hv with prev | enough
        · exact ih v prev
        · exact ha v (enoughMono enough ih)
    exact fun v => incl T v (h v)
  · intro h
    let A := fun v => ∃ i, Active adj t S i v
    have cls : Closed adj t A := by
      rintro v ⟨L,nd,len,ok⟩
      obtain ⟨i, hi⟩ := supportRound (S:=S) (adj:=adj) (t:=t) (L:=L)
        (fun u hu => (ok u hu).2)
      exact ⟨i+1, Or.inr ⟨L,nd,len,fun u hu => ⟨(ok u hu).1,hi u hu⟩⟩⟩
    have all := h A (fun v hv => ⟨0,hv⟩) cls
    obtain ⟨i,hi⟩ := supportRound (S:=S) (adj:=adj) (t:=t) (L:=Finset.univ.toList)
      (fun u _ => all u)
    exact ⟨i, fun v => hi v (by simp)⟩

open SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)} {ρ : ℝ} {k : ℕ}

theorem can_closed :
    Can ρ G k ↔ ∃ S : List (Fin n), S.length ≤ k ∧
      ∀ A, (∀ v ∈ S, A v) → Closed G.Adj (demand ρ G) A → ∀ v, A v := by
  constructor
  · rintro ⟨S,_,le,h⟩
    exact ⟨S,le,wins_closed.mp h⟩
  · rintro ⟨S,le,h⟩
    exact ⟨S.dedup, List.nodup_dedup _, (List.dedup_sublist S).length_le.trans le,
      wins_closed.mpr (fun A hs => h A (fun v hv => hs v (List.mem_dedup.mpr hv)))⟩

theorem enough_card (t : Fin n → ℕ) (v : Fin n) (A : Fin n → Prop)
    [DecidablePred A] [Fintype (G.neighborSet v)] :
    Enough G.Adj t v A ↔ t v ≤ ((G.neighborFinset v).filter A).card := by
  constructor
  · rintro ⟨L,nd,len,ok⟩
    rw [← len, ← List.toFinset_card_of_nodup nd]
    apply Finset.card_le_card
    intro u hu
    obtain ⟨e,ha⟩ := ok u (List.mem_toFinset.mp hu)
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr e,ha⟩
  · intro h
    let L := ((G.neighborFinset v).filter A).toList
    have len : t v ≤ L.length := by simpa [L] using h
    have nd : L.Nodup := Finset.nodup_toList _
    refine ⟨L.take (t v),nd.take,by simp [List.length_take, Nat.min_eq_left len],?_⟩
    intro u hu
    have mem : u ∈ (G.neighborFinset v).filter A :=
      Finset.mem_toList.mp (List.mem_of_mem_take hu)
    exact ⟨(G.mem_neighborFinset v u).mp (Finset.mem_filter.mp mem).1,
      (Finset.mem_filter.mp mem).2⟩

theorem demand_eq (ρ : ℝ) (G : SimpleGraph (Fin n)) (v : Fin n)
    [Fintype (G.neighborSet v)] : demand ρ G v = thresh ρ (G.degree v) := by
  unfold demand thresh
  rw [Nat.card_eq_fintype_card]
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card]

theorem demand_bound (hρ : 0 < ρ) (h1 : ρ ≤ 1) (v : Fin n) (a : ℕ)
    (ha : a < demand ρ G v) : (param ρ + 1)*a < Nat.card (G.neighborSet v) :=
  thresh_degree hρ h1 _ _ ha

end P268
