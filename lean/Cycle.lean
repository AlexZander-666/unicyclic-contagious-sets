import Budget

/-!
# Scheduling roots on a simple cycle

The cyclic order is the input list. Edges point from each element to its
successor, including the last-to-first edge. The two directions of support
at a vertex use the incoming and outgoing edge, respectively.
-/
namespace P268.Cycle
open scoped Classical
variable {V : Type}

def count (xs : List (V × Nat)) (i : Nat) : Nat :=
  xs.countP (fun a => a.2 == i)

def Edge (ys : List V) (u v : V) : Prop :=
  (∃ l r, ys = l ++ u :: v :: r) ∨ (∃ l, ys = v :: l ++ [u])

def Walk (E : V → V → Prop) (a : V) : List V → V → Prop
  | [], b => E a b
  | u :: us, b => E a u ∧ Walk E u us b

theorem walkSplit (E : V → V → Prop) (a : V) (l : List V) (u : V) (r : List V) (b : V) :
    Walk E a (l ++ u :: r) b ↔ Walk E a l u ∧ Walk E u r b := by
  induction l generalizing a with
  | nil => simp [Walk]
  | cons z zs ih => simp [Walk, ih, and_assoc]

theorem walkBase (a : V) (xs : List V) (hc : 3 ≤ (a :: xs).length) : Walk (Edge (a :: xs)) a xs a := by
  suffices aux : ∀ ys : List V, ∀ u : V, ∀ p : List V, a :: xs = p ++ u :: ys →
      Walk (Edge (a :: xs)) u ys a from aux xs a [] rfl
  intro ys
  induction ys with
  | nil =>
    intro u p h
    cases p with
    | nil =>
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      -- A singleton is irrelevant to simple cycles.
      simp at hc
    | cons z p =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact Or.inr ⟨p, rfl⟩
  | cons z ys ih =>
    intro u p h
    refine ⟨Or.inl ⟨p, ys, h⟩, ih z (p ++ [u]) ?_⟩
    simpa using h

theorem walkCut (a : V) (l r : List V) (hc : 3 ≤ (l ++ a :: r).length) :
    Walk (Edge (l ++ a :: r)) a (r ++ l) a := by
  cases l with
  | nil =>
    simp only [List.nil_append, List.append_nil]
    exact walkBase a r hc
  | cons b l =>
    have h := (walkSplit _ b l a r b).mp (walkBase b (l ++ a :: r) hc)
    exact (walkSplit _ a r b l a).mpr ⟨h.2,h.1⟩

def Good (E : V → V → Prop) (a : V) : List V → V → Prop
  | [], _ => True
  | v :: vs, b => E a v ∧ E v (vs.headD b) ∧ a ≠ vs.headD b ∧ Good E v vs b

theorem goodOfWalk {E : V → V → Prop} {a b : V} {ys : List V}
    (h : Walk E a ys b) (nd : (a :: ys).Nodup) (nb : b ∉ ys)
    (hl : a = b → 2 ≤ ys.length) : Good E a ys b := by
  induction ys generalizing a with
  | nil => trivial
  | cons v vs ih =>
    rw [List.nodup_cons] at nd
    rw [List.mem_cons, not_or] at nb
    refine ⟨h.1, ?_, ?_, ih h.2 nd.2 nb.2 (fun e => (nb.1 e.symm).elim)⟩
    · cases vs with
      | nil => exact h.2
      | cons => exact h.2.1
    · cases vs with
      | nil => intro e; have hbad := hl e; simp at hbad
      | cons z zs =>
        intro e
        exact nd.1 (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl e)))

/-- At a cycle root, both supporters must be distinct and earlier. -/
def Closed (E : V → V → Prop) (xs : List (V × Nat)) (A : V → Prop) : Prop :=
  ∀ a ∈ xs, ∀ u w, E u a.1 → E a.1 w → u ≠ w →
    a.2 ≤ (if A u then 1 else 0) + (if A w then 1 else 0) → A a.1

theorem tailHead {xs : List (V × Nat)} {b : V} {A : V → Prop}
    (h : ∀ a ∈ xs, A a.1) (hb : A b) : A ((xs.map Prod.fst).headD b) := by
  cases xs with
  | nil => exact hb
  | cons z zs => exact h z (by simp)

/-- If the left endpoint may be waiting, set pending. On the next demand
of two, pay for that vertex. A demand of one transmits in either direction. -/
theorem path (xs : List (V × Nat)) (pending : Bool) (hd : ∀ a ∈ xs, a.2 ≤ 2) :
    ∃ S : List V, S.Sublist (xs.map Prod.fst) ∧
      2 * S.length ≤ count xs 2 + (if pending then 1 else 0) ∧
      ∀ (A : V → Prop) (E : V → V → Prop) (u b : V),
        Good E u (xs.map Prod.fst) b → (pending = false → A u) → A b →
        (∀ v ∈ S, A v) → Closed E xs A → ∀ a ∈ xs, A a.1 := by
  induction xs generalizing pending with
  | nil =>
    refine ⟨[], .refl _, by simp, ?_⟩
    simp
  | cons a xs ih =>
    have ha := hd a (by simp)
    have ht : ∀ z ∈ xs, z.2 ≤ 2 := fun z hz => hd z (List.mem_cons_of_mem _ hz)
    have c : count (a :: xs) 2 = count xs 2 + if a.2 = 2 then 1 else 0 := by
      simp [count, List.countP_cons]
    by_cases hp : a.2 = 2 ∧ pending = true
    · obtain ⟨S, sub, size, ok⟩ := ih false ht
      refine ⟨a.1 :: S, sub.cons_cons _, ?_, ?_⟩
      · simp [c, hp.1, hp.2] at size ⊢
        omega
      intro A E u b g _ hb hs cl
      have aa := hs a.1 (by simp)
      have tail := ok A E a.1 b g.2.2.2 (fun _ => aa) hb
        (fun v hv => hs v (List.mem_cons_of_mem _ hv))
        (fun z hz => cl z (List.mem_cons_of_mem _ hz))
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact aa
      exact tail z hz
    · obtain ⟨S, sub, size, ok⟩ := ih (if a.2 = 2 then true else pending) ht
      refine ⟨S, sub.cons _, ?_, ?_⟩
      · by_cases h : a.2 = 2 <;> simp [c, h] at size ⊢ <;> omega
      intro A E u b g hu hb hs cl
      have left (he : (if a.2 = 2 then true else pending) = false) : A a.1 := by
        split at he
        · contradiction
        exact cl a (by simp) u _ g.1 g.2.1 g.2.2.1 (by rw [if_pos (hu he)]; omega)
      have tail := ok A E a.1 b g.2.2.2 left hb hs
        (fun z hz => cl z (List.mem_cons_of_mem _ hz))
      have aa : A a.1 := by
        apply cl a (by simp) u _ g.1 g.2.1 g.2.2.1
        rw [if_pos (tailHead tail hb)]
        by_cases h2 : a.2 = 2
        · have hf : pending = false := by cases pending <;> simp_all
          simp [h2, hu hf]
        omega
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact aa
      exact tail z hz


/-- Choose an anchor whenever possible. Otherwise pay for a demand of two,
or any vertex if all demands are one. -/
theorem pivot (xs : List (V × Nat)) (hc : 3 ≤ xs.length) :
    ∃ a ∈ xs, a.2 = 0 ∨ (count xs 0 = 0 ∧ (a.2 = 2 ∨ count xs 2 = 0)) := by
  by_cases h : 0 < count xs 0
  · obtain ⟨a, ha, e⟩ := List.countP_pos_iff.mp h
    exact ⟨a, ha, Or.inl (eq_of_beq e)⟩
  by_cases k : 0 < count xs 2
  · obtain ⟨a, ha, e⟩ := List.countP_pos_iff.mp k
    exact ⟨a, ha, Or.inr ⟨by omega, Or.inl (eq_of_beq e)⟩⟩
  cases xs with
  | nil => simp at hc
  | cons z zs => exact ⟨z, by simp, Or.inr ⟨by omega, Or.inr (by omega)⟩⟩

theorem partition (xs : List (V × Nat)) (hd : ∀ a ∈ xs, a.2 ≤ 2) :
    count xs 0 + count xs 2 + count xs 1 = xs.length := by
  induction xs with
  | nil => simp [count]
  | cons a xs ih =>
    have ha := hd a (by simp)
    specialize ih (fun z hz => hd z (List.mem_cons_of_mem _ hz))
    unfold count at *
    simp only [List.countP_cons, beq_iff_eq, List.length_cons]
    have h : a.2 = 0 ∨ a.2 = 1 ∨ a.2 = 2 := by omega
    rcases h with e | e | e <;> simp [e] <;> omega

theorem charge (x m k l d j : Nat) (hc : 3 ≤ m+k+l)
    (h : d = 0 ∧ 0 < m ∨ m = 0 ∧ (d = 2 ∨ k = 0))
    (hj : 2*j + (if d = 2 then 1 else 0) ≤ k) :
    j + (if d = 0 then 0 else 1) ≤ cost x m k l 0 := by
  unfold cost
  by_cases e : d = 0 <;> by_cases f : d = 2 <;> simp [e,f] at hj ⊢ <;> repeat' first | omega | split

/-- A single list of additional seeds works for every closed predicate.
No adjacency or closure assumptions enter the choice of seeds. -/
theorem schedule (x : Nat) (xs : List (V × Nat)) (hc : 3 ≤ xs.length)
    (hd : ∀ a ∈ xs, a.2 ≤ 2) (hn : (xs.map Prod.fst).Nodup) :
    ∃ S : List V, S ⊆ xs.map Prod.fst ∧ S.Nodup ∧
      S.length ≤ cost x (count xs 0) (count xs 2) (count xs 1) 0 ∧
      ∀ A : V → Prop, (∀ v ∈ S, A v) → (∀ a ∈ xs, a.2 = 0 → A a.1) →
        Closed (Edge (xs.map Prod.fst)) xs A → ∀ a ∈ xs, A a.1 := by
  obtain ⟨a, ha, pivoted⟩ := pivot xs hc
  obtain ⟨l,r,eq⟩ := List.append_of_mem ha
  have perm : xs.Perm (a :: (r ++ l)) := by rw [eq]; exact List.perm_append_comm
  have pm := perm.map Prod.fst
  have nd := pm.nodup hn
  have hlen := perm.length_eq
  have ht : ∀ b ∈ r ++ l, b ∈ xs :=
    fun _ hb => perm.symm.subset (List.mem_cons_of_mem _ hb)
  obtain ⟨S, sub, size, ok⟩ := path (r ++ l) false fun b hb => hd b (ht b hb)
  simp only [Bool.false_eq_true, if_false, Nat.add_zero] at size
  have he : count xs 2 = count (r ++ l) 2 + (if a.2 = 2 then 1 else 0) := by
    unfold count
    rw [perm.countP_eq _, List.countP_cons]
    simp
  have positive (e : a.2 = 0) : 0 < count xs 0 :=
    List.countP_pos_iff.mpr ⟨a,ha, by simp [e]⟩
  have bound := charge x (count xs 0) (count xs 2) (count xs 1) a.2 S.length
    (by rw [partition xs hd]; exact hc) (by omega) (by omega)
  let T := if a.2 = 0 then S else a.1 :: S
  have sub' : T.Sublist ((a :: (r ++ l)).map Prod.fst) := by
    unfold T
    split
    · exact sub.cons _
    exact sub.cons_cons _
  refine ⟨T, fun _ h => pm.symm.subset (sub'.subset h), sub'.nodup nd, ?_, ?_⟩
  · unfold T
    split <;> rename_i e <;> simpa [e] using bound
  intro A seeds zeros cl
  have aa : A a.1 := by
    by_cases e : a.2 = 0
    · exact zeros a ha e
    exact seeds _ (by simp [T, e])
  have sA : ∀ v ∈ S, A v := by
    intro v hv
    apply seeds
    unfold T
    split
    · exact hv
    exact List.mem_cons_of_mem _ hv
  have walk : Walk (Edge (xs.map Prod.fst)) a.1 ((r ++ l).map Prod.fst) a.1 := by
    rw [eq, List.map_append, List.map_cons, List.map_append]
    apply walkCut
    simp only [List.length_append, List.length_map, List.length_cons]
    rw [eq, List.length_append, List.length_cons] at hc
    exact hc
  have good := goodOfWalk walk nd (List.nodup_cons.mp nd).1
    (fun _ => by rw [List.length_map]; simp at hlen ⊢; omega)
  have rest := ok A _ _ _ good (fun _ => aa) aa sA (fun b hb => cl b (ht b hb))
  intro b hb
  rcases List.mem_cons.mp (perm.subset hb) with rfl | h
  · exact aa
  exact rest b h

end P268.Cycle
