import Closure
import Transfer

/-! Lower bounds for the ordinary low-ratio cases, including the double star.
The extra vertices may all hang from the hub outside the protected branches. -/
namespace P268
namespace Stars
open SimpleGraph Sum

variable {C L : Type} (r : C) (f : L → C) (u v : L) (b : Bool)

def graph : SimpleGraph (C ⊕ L) where
  Adj
    | inl i, inl j => i ≠ j ∧ (i = r ∨ j = r)
    | inl i, inr l => f l = i
    | inr l, inl i => f l = i
    | inr k, inr l => b = true ∧ k ≠ l ∧ ((k = u ∧ l = v) ∨ (k = v ∧ l = u))
  symm := by
    constructor
    rintro (i|k) (j|l) h
    · exact ⟨h.1.symm,h.2.symm⟩
    · exact h
    · exact h
    · exact ⟨h.1,h.2.1.symm,h.2.2.elim (fun e => .inr e.symm) (fun e => .inl e.symm)⟩
  loopless := by
    constructor
    rintro (i|k) h
    · exact h.1 rfl
    · exact h.2.1 rfl

theorem connected : (graph r f u v b).Connected := by
  have reach (i : C) : (graph r f u v b).Reachable (inl r) (inl i) := by
    by_cases h : r = i
    · subst i
      exact .refl _
    · exact Adj.reachable ⟨h, .inl rfl⟩
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨inl r, ?_⟩
  rintro (i|l)
  · exact reach i
  · exact (reach (f l)).trans (Adj.reachable (show (graph r f u v b).Adj (inl (f l)) (inr l) from rfl))

def core (i : {i : C // i ≠ r}) : Sym2 (C ⊕ L) := s(inl i.val, inl r)
def twig (l : L) : Sym2 (C ⊕ L) := s(inl (f l), inr l)

theorem edges_false :
    (graph r f u v false).edgeSet =
      Set.range (core (L := L) r) ∪ Set.range (twig f) := by
  ext ⟨x,y⟩
  rw [mem_edgeSet]
  constructor
  · intro h
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        rcases h with ⟨ne, hi | hj⟩
        · subst i
          exact .inl ⟨⟨j,ne.symm⟩, Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)⟩
        · subst j
          exact .inl ⟨⟨i,ne⟩, rfl⟩
      | inr l =>
        change f l = i at h
        subst i
        exact .inr ⟨l,rfl⟩
    | inr k =>
      cases y with
      | inl j =>
        change f k = j at h
        subst j
        exact .inr ⟨k,Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)⟩
      | inr l => exact False.elim (Bool.false_ne_true h.1)
  · rw [← mem_edgeSet]
    rintro (⟨i,h⟩|⟨l,h⟩) <;> change _ = s(x,y) at h <;> rw [← h]
    · exact show (graph r f u v false).Adj (inl i.val) (inl r) from ⟨i.property,.inr rfl⟩
    · exact show (graph r f u v false).Adj (inl (f l)) (inr l) from rfl

theorem edges_true (hu : u ≠ v) :
    (graph r f u v true).edgeSet =
      insert s(inr u,inr v) (graph r f u v false).edgeSet := by
  ext ⟨x,y⟩
  rw [Set.mem_insert_iff,mem_edgeSet,mem_edgeSet,Sym2.eq_iff]
  cases x <;> cases y <;> simp [graph]
  rename_i k l
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact hu
  · exact hu.symm

variable [Fintype C] [Fintype L]

theorem count_false : Nat.card (graph r f u v false).edgeSet + 1 = Fintype.card (C ⊕ L) := by
  classical
  have hi : Function.Injective (core (L := L) r) := by
    intro i j h
    apply Subtype.ext
    simpa [core, Sym2.eq_iff, i.property] using h
  have hj : Function.Injective (twig f) := by
    intro i j h
    exact Sum.inr.inj ((Sym2.eq_iff.mp h).resolve_right (by simp)).2
  have hd : Disjoint (Set.range (core (L := L) r)) (Set.range (twig f)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨l,h⟩
    simp [core,twig] at h
  rw [Nat.card_coe_set_eq, edges_false, Set.ncard_union_eq hd,
    Set.ncard_range_of_injective hi, Set.ncard_range_of_injective hj,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_subtype_compl (fun i => i = r)]
  have pos := Fintype.card_pos_iff.mpr (show Nonempty C from ⟨r⟩)
  simp
  omega

theorem count_true (hu : u ≠ v) :
    Nat.card (graph r f u v true).edgeSet = Fintype.card (C ⊕ L) := by
  have hn : s(inr u,inr v) ∉ (graph r f u v false).edgeSet :=
    by rw [mem_edgeSet]; exact fun h => Bool.false_ne_true h.1
  rw [Nat.card_coe_set_eq,edges_true r f u v hu,Set.ncard_insert_of_notMem hn,
    ← Nat.card_coe_set_eq]
  exact count_false r f u v

variable {ρ : ℝ} {n d : ℕ}

def branch (c : C) (z : C ⊕ L) : Prop := Sum.elim id f z = c

/-- Each selected centre has just one adjacent centre, and at least q - 1 leaves. -/
theorem protected_branch (hρ : 0 < ρ) (h1 : ρ ≤ 1) (link : f u = f v)
    (c w : C) (only : ∀ j, (c ≠ j ∧ (c = r ∨ j = r)) ↔ j = w)
    (a : Fin (param ρ + 1) → L) (ai : Function.Injective a) (af : ∀ i, f (a i) = c) :
    Barrier (graph r f u v b).Adj
      (fun z => thresh ρ (Nat.card ((graph r f u v b).neighborSet z))) (branch f c) := by
  let G := graph r f u v b
  have degree : param ρ + 2 ≤ Nat.card (G.neighborSet (inl c)) := by
    let g : Option (Fin (param ρ + 1)) → G.neighborSet (inl c)
      | none => ⟨inl w, (only w).mpr rfl⟩
      | some i => ⟨inr (a i), af i⟩
    have inj : Function.Injective g := by
      rintro (i|i) (j|j) h
      · rfl
      · have e := congrArg Subtype.val h
        simp [g] at e
      · have e := congrArg Subtype.val h
        simp [g] at e
      · have e := congrArg Subtype.val h
        simp [g] at e
        exact congrArg some (ai e)
    simpa only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] using
      Nat.card_le_card_of_injective g inj
  have threshold : 2 ≤ thresh ρ (Nat.card (G.neighborSet (inl c))) := by
    rw [← thresh_q hρ h1]
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr degree) hρ.le)
  refine ⟨⟨inl c,rfl⟩,?_⟩
  rintro (i|k) hi ⟨s,nd,len,ok⟩
  · change i = c at hi
    subst i
    have sub : s ⊆ [inl w] := by
      intro z hz
      obtain ⟨e,out⟩ := ok z hz
      cases z with
      | inl j => exact List.mem_singleton.mpr (congrArg inl ((only j).mp e))
      | inr l => exact False.elim (out e)
    have le := nd.length_le_of_subset sub
    rw [List.length_singleton] at le
    exact (Nat.not_le_of_lt (show 1 < s.length from len.symm ▸ threshold)) le
  · change f k = c at hi
    have pos : 0 < Nat.card (G.neighborSet (inr k)) :=
      Nat.card_pos_iff.mpr ⟨⟨⟨inl (f k), rfl⟩⟩, inferInstance⟩
    have hlen : 0 < s.length := len.symm ▸ thresh_pos hρ pos
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil s (List.ne_nil_of_length_pos hlen)
    obtain ⟨e,out⟩ := ok z hz
    apply out
    cases z with
    | inl j =>
      change f k = j at e
      exact e.symm.trans hi
    | inr l =>
      change f l = c
      rcases e.2.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact link.symm.trans hi
      · exact link.trans hi

/-- Attach one extra edge inside the first branch for the unicyclic witness. -/
theorem lower (hρ : 0 < ρ) (h1 : ρ ≤ 1) (hx : 0 < param ρ)
    (size : Fintype.card (C ⊕ L) = n) (i₀ : Fin d)
    (center : Fin d → C) (ci : Function.Injective center)
    (other : Fin d → C)
    (only : ∀ i j, (center i ≠ j ∧ (center i = r ∨ j = r)) ↔ j = other i)
    (a : Fin d → Fin (param ρ + 1) → L) (ai : ∀ i, Function.Injective (a i))
    (af : ∀ i j, f (a i j) = center i) :
    (∃ H : SimpleGraph (Fin n), SingleCycle H ∧ ∀ j, Can ρ H j → d ≤ j) ∧
    (∃ H : SimpleGraph (Fin n), H.IsTree ∧ ∀ j, Can ρ H j → d ≤ j) := by
  let j₀ : Fin (param ρ + 1) := ⟨0,by omega⟩
  let j₁ : Fin (param ρ + 1) := ⟨1,by omega⟩
  let l := a i₀ j₀
  let m := a i₀ j₁
  have ne : l ≠ m := fun e => Nat.zero_ne_one (congrArg Fin.val (ai i₀ e))
  have link : f l = f m := (af _ _).trans (af _ _).symm
  let B := fun i => branch f (center i)
  have disj : ∀ i k z, B i z → B k z → i = k :=
    fun _ _ _ hi hk => ci (Eq.trans (Eq.symm hi) hk)
  have valid (bit : Bool) (i : Fin d) :=
    protected_branch r f l m bit hρ h1 link (center i) (other i) (only i) (a i) (ai i) (af i)
  exact ⟨transfer_cycle size (connected r f l m true)
           ((count_true r f l m ne).trans size) B disj (valid true),
         transfer_tree size (connected r f l m false)
           ((count_false r f l m).trans size) B disj (valid false)⟩

end Stars
open SimpleGraph Sum
variable {ρ : ℝ} {n d a : ℕ}

theorem stars_lower (hρ : 0 < ρ) (h1 : ρ ≤ 1) (hx : 0 < param ρ)
    (hd : 2 ≤ d) (hn : n = d * (param ρ + 2) + a + 1) :
    (∃ H : SimpleGraph (Fin n), SingleCycle H ∧ ∀ j, Can ρ H j → d ≤ j) ∧
    (∃ H : SimpleGraph (Fin n), H.IsTree ∧ ∀ j, Can ρ H j → d ≤ j) := by
  let f : ((Fin d × Fin (param ρ + 1)) ⊕ Fin a) → Option (Fin d)
    | inl (i,_) => some i
    | inr _ => none
  refine Stars.lower none f hρ h1 hx ?_ ⟨0,by omega⟩ some (fun _ _ e => Option.some.inj e)
    (fun _ => none) ?_ (fun i j => inl (i,j)) ?_ (fun _ _ => rfl)
  · simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    rw [hn, Nat.mul_succ d (param ρ + 1)]
    omega
  · intro i j
    simp
    intro h
    subst j
    simp
  · intro i j k e
    exact congrArg Prod.snd (Sum.inl.inj e)

theorem double_lower (hρ : 0 < ρ) (h1 : ρ ≤ 1) (hx : 0 < param ρ)
    (hn : n = 2 * (param ρ + 2)) :
    (∃ H : SimpleGraph (Fin n), SingleCycle H ∧ ∀ j, Can ρ H j → 2 ≤ j) ∧
    (∃ H : SimpleGraph (Fin n), H.IsTree ∧ ∀ j, Can ρ H j → 2 ≤ j) := by
  let f : Fin 2 × Fin (param ρ + 1) → Fin 2 := Prod.fst
  refine Stars.lower 0 f hρ h1 hx (d:=2) ?_ 0 id Function.injective_id
    (fun i => 1 - i) ?_ (fun i j => (i,j)) ?_ (fun _ _ => rfl)
  · simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    omega
  · decide
  · intro i j k e
    exact congrArg Prod.snd e

end P268
