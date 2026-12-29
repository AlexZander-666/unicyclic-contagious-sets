import Std

/-!
# Synchronous closure and strict earlier-neighbor witnesses

At an integer threshold t, t distinct eligible neighbors suffice. Vertices are abstract,
and adjacency can be instantiated by the undirected adjacency of any finite simple graph.
-/
namespace P268
variable {V : Type} (adj : V → V → Prop) (t : V → Nat) (seeds : List V)

/-- At least t(v) distinct active neighbors are available. -/
def Enough (v : V) (A : V → Prop) : Prop :=
  ∃ L : List V, L.Nodup ∧ L.length = t v ∧ ∀ u ∈ L, adj v u ∧ A u

/-- The original simultaneous irreversible process. -/
def Active : Nat → V → Prop
  | 0, v => v ∈ seeds
  | i+1, v => Active i v ∨ Enough adj t v (Active i)

/-- All vertices are active at a common round. -/
def Wins : Prop := ∃ T, ∀ v, Active adj t seeds T v

/-- Only strictly earlier vertices may be used as supporters. -/
def Certificate : Prop :=
  ∃ r : V → Nat, (∃ T, ∀ v, r v < T) ∧
    ∀ v, v ∈ seeds ∨ Enough adj t v (fun u ↦ r u < r v)

variable {adj t seeds}

theorem enoughMono {A B : V → Prop} {v : V}
    (h : Enough adj t v A) (imp : ∀ u, A u → B u) : Enough adj t v B := by
  obtain ⟨L, nd, card, ok⟩ := h
  exact ⟨L, nd, card, fun u hu ↦ ⟨(ok u hu).1, imp u (ok u hu).2⟩⟩

theorem later {i j : Nat} {v : V} (h : Active adj t seeds i v) (le : i ≤ j) :
    Active adj t seeds j v := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem firstTime {v : V} {T : Nat} (h : Active adj t seeds T v) :
    ∃ r, r ≤ T ∧ Active adj t seeds r v ∧ ∀ j, Active adj t seeds j v → r ≤ j := by
  induction T with
  | zero => exact ⟨0, Nat.le_refl _, h, fun j _ ↦ Nat.zero_le j⟩
  | succ T ih =>
    by_cases prev : Active adj t seeds T v
    · obtain ⟨r, le, hr, least⟩ := ih prev
      exact ⟨r, by omega, hr, least⟩
    · refine ⟨T+1, Nat.le_refl _, h, ?_⟩
      intro j hj
      by_cases hj' : j ≤ T
      · exact False.elim (prev (later hj hj'))
      · omega

/-- Exact equivalence, including ties, delayed seeds, and an empty seed set. -/
theorem winsIffCertificate : Wins adj t seeds ↔ Certificate adj t seeds := by
  constructor
  · rintro ⟨T, h⟩
    let r : V → Nat := fun v ↦ Classical.choose (firstTime (h v))
    have spec (v : V) : r v ≤ T ∧ Active adj t seeds (r v) v ∧
        ∀ j, Active adj t seeds j v → r v ≤ j := Classical.choose_spec (firstTime (h v))
    refine ⟨r, ⟨T+1, fun v ↦ Nat.lt_succ_of_le (spec v).1⟩, ?_⟩
    intro v
    have hv := (spec v).2.1
    cases e : r v with
    | zero =>
      rw [e] at hv
      exact Or.inl hv
    | succ i =>
      rw [e] at hv
      rcases hv with prev | ready
      · have hn := (spec v).2.2 i prev
        omega
      · exact Or.inr (enoughMono ready fun u a ↦ Nat.lt_succ_of_le ((spec u).2.2 i a))
  · rintro ⟨r, ⟨T, cap⟩, cert⟩
    have reach (j : Nat) : ∀ v, r v < j → Active adj t seeds j v := by
      induction j with
      | zero => intro v hv; omega
      | succ j ih =>
        intro v hv
        rcases cert v with seed | ready
        · exact later (i := 0) (show Active adj t seeds 0 v from seed) (Nat.zero_le _)
        · exact Or.inr (enoughMono ready fun u hu ↦ ih u (by omega))
    exact ⟨T, fun v ↦ reach T v (cap v)⟩

/-- No member can be activated using even all the vertices outside the set. -/
def Barrier (adj : V → V → Prop) (t : V → Nat) (A : V → Prop) : Prop :=
  (∃ v, A v) ∧ ∀ v, A v → ¬Enough adj t v (fun u ↦ ¬A u)

theorem mustHit {A : V → Prop} (hA : Barrier adj t A) (hw : Wins adj t seeds) :
    ∃ v ∈ seeds, A v := by
  apply Classical.byContradiction
  intro hn
  have avoid (j : Nat) : ∀ v, Active adj t seeds j v → ¬A v := by
    induction j with
    | zero => exact fun v hv ha ↦ hn ⟨v, hv, ha⟩
    | succ j ih =>
      intro v hv ha
      rcases hv with old | ready
      · exact ih v old ha
      · exact hA.2 v ha (enoughMono ready ih)
  obtain ⟨v, hv⟩ := hA.1
  obtain ⟨j, hj⟩ := hw
  exact avoid j v (hj v) hv

theorem hitCount {families : List (V → Prop)}
    (sep : families.Pairwise (fun A B ↦ ∀ v, A v → ¬B v))
    (hit : ∀ A ∈ families, ∃ v ∈ seeds, A v) : families.length ≤ seeds.length := by
  classical
  induction families generalizing seeds with
  | nil => simp
  | cons A tail ih =>
    obtain ⟨sepA, pair⟩ := List.pairwise_cons.mp sep
    obtain ⟨v, hv, ha⟩ := hit A (by simp)
    have hrest : ∀ B ∈ tail, ∃ u ∈ seeds.erase v, B u := by
      intro B hB
      obtain ⟨u, hu, hb⟩ := hit B (List.mem_cons_of_mem A hB)
      have ne : u ≠ v := by
        intro e
        subst u
        exact sepA B hB v ha hb
      exact ⟨u, (List.mem_erase_of_ne ne).2 hu, hb⟩
    have bound := ih pair hrest
    rw [List.length_erase_of_mem hv] at bound
    have pos := List.length_pos_of_mem hv
    rw [List.length_cons]
    omega

/-- A lower bound only. No packing equality is asserted for a cycle. -/
theorem disjointLower {families : List (V → Prop)}
    (sep : families.Pairwise (fun A B ↦ ∀ v, A v → ¬B v))
    (valid : ∀ A ∈ families, Barrier adj t A) (hw : Wins adj t seeds) :
    families.length ≤ seeds.length :=
  hitCount sep fun A ha ↦ mustHit (valid A ha) hw

end P268
