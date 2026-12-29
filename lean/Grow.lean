import Edges
import Branch
namespace P268
open SimpleGraph Branch
variable {V : Type} {adj : V → V → Prop} {e : ℕ} {out : V → List V}

/-- Partial forests specify distinct neighbors but need not yet exhaust degrees. -/
def PartialGrove (adj : V → V → Prop) (e : ℕ) (out : V → List V) :
    Grove V → Prop
  | .nil => True
  | .cons v k t =>
    (out v).length = e ∧ (k.roots ++ out v).Nodup ∧ Holds (adj v) (k.roots ++ out v) ∧
    PartialGrove adj 1 (fun _ => [v]) k ∧ PartialGrove adj e out t

theorem roots_sub (g : Grove V) : g.roots ⊆ g.nodes := by
  induction g with
  | nil => exact fun _ h => h
  | cons v k t _ ih =>
    intro u hu
    simp only [Grove.roots,List.mem_cons] at hu
    simp only [Grove.nodes,List.mem_append,List.mem_cons]
    exact hu.elim (fun h => .inl (.inl h)) (fun h => .inr (ih h))

theorem extend {g : Grove V} {a b : V} (ok : PartialGrove adj e out g)
    (ha : a ∈ g.nodes) (hb : b ∉ g.nodes) (ab : adj a b) (ba : adj b a)
    (fresh : ∀ v ∈ g.roots, b ∉ out v) :
    ∃ g' : Grove V, PartialGrove adj e out g' ∧ g'.roots = g.roots ∧
      g'.nodes.Perm (b :: g.nodes) := by
  induction g generalizing e out with
  | nil => simp [Grove.nodes] at ha
  | cons v k t ik it =>
    obtain ⟨len,nd,edges,okK,okT⟩ := ok
    simp only [Grove.nodes,List.mem_append,List.mem_cons,not_or] at ha hb
    simp only [Grove.roots,List.mem_cons] at fresh
    rcases ha with (rfl | h) | h
    · refine ⟨.cons a (.cons b .nil k) t, ?_, rfl, ?_⟩
      · refine ⟨len,?_,?_,?_,okT⟩
        · change (b :: (k.roots ++ out a)).Nodup
          rw [List.nodup_cons]
          exact ⟨fun hm => (List.mem_append.mp hm).elim
            (fun m => hb.1.2 (roots_sub k m)) (fresh a (Or.inl rfl)),nd⟩
        · exact holds_cons.mpr ⟨ab,edges⟩
        · exact ⟨rfl,by simp [Grove.roots],by simpa [Grove.roots,Holds] using ba,trivial,okK⟩
      · simp only [Grove.nodes,List.cons_append,List.nil_append]
        exact List.Perm.swap _ _ _
    · obtain ⟨k',ok',eq,perm⟩ := ik okK h hb.1.2 (by simp [hb.1.1])
      refine ⟨.cons v k' t, ?_,rfl,?_⟩
      · rw [PartialGrove,eq]
        exact ⟨len,nd,edges,ok',okT⟩
      · exact ((perm.cons v).append_right t.nodes).trans (List.Perm.swap _ _ _)
    · obtain ⟨t',ok',eq,perm⟩ := it okT h hb.2 (fun u hu => fresh u (Or.inr hu))
      refine ⟨.cons v k t', ⟨len,nd,edges,okK,ok'⟩, by simp [Grove.roots,eq], ?_⟩
      exact (perm.append_left (v :: k.nodes)).trans List.perm_middle
end P268
