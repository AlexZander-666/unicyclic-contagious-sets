import Grow
namespace P268
open SimpleGraph Branch
variable {n e : ℕ} {G : SimpleGraph (Fin n)} {out : Fin n → List (Fin n)}

noncomputable def deg (G : SimpleGraph (Fin n)) (v : Fin n) :=
  Nat.card (G.neighborSet v)

theorem distinct_bound {v : Fin n} {L : List (Fin n)}
    (nd : L.Nodup) (h : Holds (G.Adj v) L) : L.length ≤ deg G v := by
  classical
  rw [← List.toFinset_card_of_nodup nd, deg, Nat.card_eq_fintype_card,
      card_neighborSet_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun u hu => (G.mem_neighborFinset v u).mpr (h u (List.mem_toFinset.mp hu))

theorem incidence {g : Grove (Fin n)}
    (h : PartialGrove G.Adj e out g) :
    2 * g.nodes.length + e*g.roots.length ≤ (g.nodes.map (deg G)).sum + 2*g.roots.length ∧
    (2 * g.nodes.length + e*g.roots.length = (g.nodes.map (deg G)).sum + 2*g.roots.length →
      Valid G.Adj (deg G) e out g) := by
  induction g generalizing e out with
  | nil => simp [Grove.nodes,Grove.roots,Valid]
  | cons v k t ik it =>
    obtain ⟨len,nd,edges,okK,okT⟩ := h
    obtain ⟨lk,ek⟩ := ik okK
    obtain ⟨lt,et⟩ := it okT
    have lv := distinct_bound nd edges
    rw [List.length_append,len] at lv
    simp only [Grove.nodes,Grove.roots,List.length_append,List.length_cons,List.map_append,
      List.map_cons,List.sum_append,List.sum_cons,Nat.mul_add,Nat.mul_one] at *
    exact ⟨by omega, fun eq => ⟨⟨len,by omega,nd,edges⟩,ek (by omega),et (by omega)⟩⟩

theorem full {g : Grove (Fin n)} (hc : G.Connected)
    (ok : PartialGrove G.Adj e out g) (nd : g.nodes.Nodup)
    (ne : g.nodes ≠ []) (ext : ∀ v ∈ g.roots, out v ⊆ g.roots) :
    ∃ f : Grove (Fin n), f.roots = g.roots ∧ PartialGrove G.Adj e out f ∧
      f.nodes.Nodup ∧ ∀ v, v ∈ f.nodes := by
  by_cases done : ∀ v, v ∈ g.nodes
  · exact ⟨g,rfl,ok,nd,done⟩
  obtain ⟨a,ha,b,hb,ab⟩ := grow_step hc g.nodes ne done
  obtain ⟨g',ok',eq,perm⟩ := extend ok ha hb ab ab.symm
    (fun v hv hu => hb (roots_sub g (ext v hv hu)))
  have nd' := perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hb,nd⟩)
  have le : g'.nodes.length ≤ n := by
    rw [← List.toFinset_card_of_nodup nd']
    simpa using Finset.card_le_univ g'.nodes.toFinset
  have len := perm.length_eq
  rw [List.length_cons] at len
  obtain ⟨f,hf,rest⟩ := full hc ok' nd' (by intro z; simp [z] at len) (by rw [eq]; exact ext)
  exact ⟨f,hf.trans eq,rest⟩
termination_by n - g.nodes.length
decreasing_by
  have l := perm.length_eq
  rw [List.length_cons] at l
  have _z : g'.nodes.length ≤ n := by
    rw [← List.toFinset_card_of_nodup nd']
    simpa using Finset.card_le_univ g'.nodes.toFinset
  omega

def bare {V : Type} : List V → Grove V
  | [] => .nil
  | v :: vs => .cons v .nil (bare vs)

theorem bare_ok {L : List (Fin n)}
    (init : ∀ v ∈ L, (out v).length = e ∧ (out v).Nodup ∧
       ∀ u ∈ out v, G.Adj v u ∧ u ∈ L) :
    (bare L).roots = L ∧ (bare L).nodes = L ∧ PartialGrove G.Adj e out (bare L) := by
  suffices aux : ∀ K : List (Fin n), K ⊆ L → (bare K).roots = K ∧
      (bare K).nodes = K ∧ PartialGrove G.Adj e out (bare K) from aux L (by simp)
  intro K
  induction K with
  | nil => exact fun _ => ⟨rfl,rfl,trivial⟩
  | cons v K ih =>
    intro sub
    obtain ⟨r,nd,ok⟩ := ih (fun _ hu => sub (List.mem_cons_of_mem _ hu))
    obtain ⟨len,uniq,edges⟩ := init v (sub (by simp))
    exact ⟨by simp [bare,Grove.roots,r],by simp [bare,Grove.nodes,nd],
      len,uniq,(fun u hu => (edges u hu).1),trivial,ok⟩

theorem decompose {L : List (Fin n)} (hc : G.Connected) (nd : L.Nodup) (ne : L ≠ [])
    (init : ∀ v ∈ L, (out v).length = e ∧ (out v).Nodup ∧
       ∀ u ∈ out v, G.Adj v u ∧ u ∈ L)
    (total : 2*n + e*L.length = (∑ v, deg G v) + 2*L.length) :
    ∃ g : Grove (Fin n), g.roots = L ∧ Valid G.Adj (deg G) e out g ∧
       g.nodes.length = n ∧ ∀ v, v ∈ g.nodes := by
  obtain ⟨r,q,ok⟩ := bare_ok init
  obtain ⟨g,rg,hg,ng,cg⟩ := full hc ok (by rwa [q]) (by rwa [q])
    (by rw [r]; exact fun v hv _ hu => ((init v hv).2.2 _ hu).2)
  have roots := rg.trans r
  have univ : g.nodes.toFinset = Finset.univ := by ext; simp [cg]
  have sz : g.nodes.length = n := by
    rw [← List.toFinset_card_of_nodup ng,univ]; simp
  refine ⟨g,roots,(incidence hg).2 ?_,sz,cg⟩
  rw [sz, roots, ← List.sum_toFinset _ ng, univ]
  exact total
end P268
