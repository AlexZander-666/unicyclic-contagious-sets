import Cycle
import Specification

namespace P268.Cycle
variable {V : Type} {L : List V} {u v : V}

/-- A cut at a specified vertex is unique in a list without repeats. -/
theorem cutUnique {l r p q : List V} (hn : L.Nodup)
    (h : L = l ++ u :: r) (h' : L = p ++ u :: q) : l = p ∧ r = q := by
  subst L
  induction l generalizing p with
  | nil =>
    cases p with
    | nil => simp_all
    | cons a p =>
      obtain ⟨e, e'⟩ := List.cons.inj h'
      have hh := (List.nodup_cons.mp hn).1
      exact (hh (by rw [e']; simp)).elim
  | cons a l ih =>
    cases p with
    | nil =>
      obtain ⟨e, e'⟩ := List.cons.inj h'
      have hh := (List.nodup_cons.mp hn).1
      exact (hh (by simp [e])).elim
    | cons b p =>
      obtain ⟨e,e'⟩ := List.cons.inj h'
      obtain ⟨rfl, rfl⟩ := ih (List.nodup_cons.mp hn).2 e'
      exact ⟨by rw [e], rfl⟩

theorem edgeMem (h : Edge L u v) : u ∈ L ∧ v ∈ L := by
  rcases h with ⟨l,r,rfl⟩ | ⟨l,rfl⟩ <;> simp

theorem edgeHeads (h : Edge L u v) :
    (∃ l r, L = l ++ u :: r ∧ (r ++ l).head? = some v) ∧
    (∃ l r, L = l ++ v :: r ∧ (r ++ l).getLast? = some u) := by
  rcases h with ⟨l,r,rfl⟩ | ⟨l,rfl⟩
  · exact ⟨⟨l, v :: r, rfl, rfl⟩, ⟨l ++ [u], r, by simp, by
      rw [← List.append_assoc]; exact List.getLast?_concat⟩⟩
  · exact ⟨⟨v :: l, [], rfl, rfl⟩, ⟨[], l ++ [u], rfl, by simp⟩⟩

theorem nextUnique {w : V} (hn : L.Nodup) (h : Edge L u v) (g : Edge L u w) : v = w := by
  obtain ⟨l,r,e,hv⟩ := (edgeHeads h).1
  obtain ⟨p,q,f,hw⟩ := (edgeHeads g).1
  obtain ⟨rfl,rfl⟩ := cutUnique hn e f
  exact Option.some.inj (hv.symm.trans hw)

theorem prevUnique {w : V} (hn : L.Nodup) (h : Edge L v u) (g : Edge L w u) : v = w := by
  obtain ⟨l,r,e,hv⟩ := (edgeHeads h).2
  obtain ⟨p,q,f,hw⟩ := (edgeHeads g).2
  obtain ⟨rfl,rfl⟩ := cutUnique hn e f
  exact Option.some.inj (hv.symm.trans hw)

theorem pairAt (hc : 3 ≤ L.length) (hn : L.Nodup) (hu : u ∈ L) :
    ∃ p q, Edge L p u ∧ Edge L u q ∧ p ≠ q := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hu
  have w := walkCut u l r hc
  have perm : (l ++ u :: r).Perm (u :: (r ++ l)) := List.perm_append_comm
  have nd := perm.nodup hn
  have hlen : 2 ≤ (r ++ l).length := by simp at hc ⊢; omega
  obtain ⟨q,ys,e⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp (by omega : 0 < (r ++ l).length))
  rw [e] at nd w hlen
  have hy : ys ≠ [] := by intro he; simp [he] at hlen
  let p := ys.getLast hy
  have he : ys.dropLast ++ [p] = ys := List.dropLast_concat_getLast hy
  have hq := w.1
  have wp := w.2
  rw [← he] at wp
  have hp := ((walkSplit _ q ys.dropLast p [] u).mp wp).2
  refine ⟨p,q,hp,hq,?_⟩
  intro eq
  have no := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  exact no (by rw [← eq]; exact List.getLast_mem hy)


theorem chainAdj {R : V → V → Prop} {l r : List V}
    (h : List.IsChain R (l ++ u :: v :: r)) : R u v := by
  induction l with
  | nil => exact (List.isChain_cons_cons.mp h).1
  | cons a l ih => exact ih h.tail

theorem adjOfEdge {G : SimpleGraph V} {a : V} (c : G.Walk a a)
    (h : Edge c.support.tail u v) : G.Adj u v := by
  have w := c.isChain_adj_support
  rcases h with ⟨l,r,h⟩ | ⟨l,h⟩
  · have ht := w.tail
    rw [h] at ht
    exact chainAdj ht
  · have e := c.cons_tail_support.symm
    rw [h] at e
    have f : a = u := by
      have z := c.dropLast_support_concat.trans e
      change c.support.dropLast ++ [a] = (a :: v :: l) ++ [u] at z
      exact (List.cons.inj (List.append_inj_right' z rfl)).1
    rw [e] at w
    rw [← f]
    exact (List.isChain_cons_cons.mp w).1

/-- Selecting the predecessor and successor supplies both incidences
of every edge. Only the chosen cycle's edges are claimed here. -/
theorem outList {G : SimpleGraph V} (hc : 3 ≤ L.length) (hn : L.Nodup)
    (hadj : ∀ u v, Edge L u v → G.Adj u v) :
    ∃ out : V → List V,
      (∀ v ∈ L, (out v).length = 2 ∧ (out v).Nodup ∧
        ∀ u ∈ out v, G.Adj v u ∧ u ∈ L) ∧
      ∀ u v, Edge L u v → u ∈ out v ∧ v ∈ out u := by
  classical
  have localPair (a : V) : ∃ s : List V, a ∈ L →
      s.length = 2 ∧ s.Nodup ∧ (∀ u ∈ s, G.Adj a u ∧ u ∈ L) ∧
        (∀ u, Edge L u a → u ∈ s) ∧ (∀ u, Edge L a u → u ∈ s) := by
    by_cases ha : a ∈ L
    · obtain ⟨p,q,hp,hq,hne⟩ := pairAt hc hn ha
      refine ⟨[p,q], fun _ => ⟨rfl, by simp [hne], ?_, ?_, ?_⟩⟩
      · intro u hu
        simp at hu
        rcases hu with rfl | rfl
        · exact ⟨(hadj _ _ hp).symm, (edgeMem hp).1⟩
        exact ⟨hadj _ _ hq, (edgeMem hq).2⟩
      · intro u hu
        simp [prevUnique hn hu hp]
      · intro u hu
        simp [nextUnique hn hu hq]
    exact ⟨[], fun h => (ha h).elim⟩
  let out := fun v => Classical.choose (localPair v)
  have spec := fun v => Classical.choose_spec (localPair v)
  refine ⟨out, ?_, ?_⟩
  · intro v hv
    exact ⟨(spec v hv).1,(spec v hv).2.1,(spec v hv).2.2.1⟩
  · intro u v h
    obtain ⟨hu,hv⟩ := edgeMem h
    exact ⟨(spec v hv).2.2.2.1 u h,(spec u hu).2.2.2.2 v h⟩

/-- A simple cycle in the given graph produces an ordered list usable
by the scheduling lemma, along with two actual neighbors at each root. -/
theorem ring {n : Nat} {G : SimpleGraph (Fin n)} (h : SingleCycle G) :
    ∃ (L : List (Fin n)) (out : Fin n → List (Fin n)),
      3 ≤ L.length ∧ L.Nodup ∧
      (∀ v ∈ L, (out v).length = 2 ∧ (out v).Nodup ∧
        ∀ u ∈ out v, G.Adj v u ∧ u ∈ L) ∧
      ∀ u v, Edge L u v → u ∈ out v ∧ v ∈ out u := by
  obtain ⟨_,a,c,hc,_⟩ := h
  have len : 3 ≤ c.support.tail.length := by
    simpa [List.length_tail, c.length_support] using hc.isCircuit.three_le_length
  obtain ⟨out,spec,edges⟩ := outList len hc.support_nodup (fun _ _ => adjOfEdge c)
  exact ⟨_,out,len,hc.support_nodup,spec,edges⟩

end P268.Cycle
