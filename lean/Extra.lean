import Transfer

namespace P268
open SimpleGraph

/- Blocks of three. Block zero spans the triangle. In block i+1, the
first vertex is a center joined to triangle vertex i and to both leaves. -/
namespace Special
variable {n d : ℕ}

def link (a b : ℕ) : Prop :=
  a < b ∧ ((b < 3) ∨ (a = if b % 3 = 0 then b / 3 - 1 else b / 3 * 3))

instance (a b : ℕ) : Decidable (link a b) := by unfold link; infer_instance

def graph (n : ℕ) : SimpleGraph (Fin n) where
  Adj v w := link v w ∨ link w v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun a => lt_irrefl _ a.1) (fun a => lt_irrefl _ a.1)⟩

instance : DecidableRel (graph n).Adj :=
  fun a b => inferInstanceAs (Decidable (link a b ∨ link b a))

def nb (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter ((graph n).Adj v)

def block (i : Fin d) (v : Fin n) : Prop := v.val / 3 = i.val

instance (i : Fin d) (v : Fin n) : Decidable (block i v) :=
  inferInstanceAs (Decidable (v.val / 3 = i.val))

abbrev checks (n d : ℕ) : Prop :=
  (∀ v : Fin n, v.val = 0 ∨ ∃ w < v, (graph n).Adj v w) ∧
  (∑ v : Fin n, (nb v).card) = 2*n ∧
  ∀ i : Fin d, (∃ v : Fin n, block i v) ∧ ∀ v : Fin n, block i v →
    let outside := ((nb v).filter fun u => ¬block i u).card
    (0 < (nb v).card ∧ outside = 0) ∨ ((nb v).card = 3 ∧ outside = 1)

theorem check12 : checks 12 4 := by decide +kernel

theorem check9 : checks 9 3 := by decide +kernel

theorem connected [NeZero n] (h : checks n d) : (graph n).Connected :=
  let reach : ∀ v : Fin n, (graph n).Reachable v 0 :=
    fun v => WellFoundedLT.induction (motive := fun x => (graph n).Reachable x 0) v
      fun x ih => (h.1 x).elim
        (fun hz => (show x = 0 from Fin.ext hz) ▸ Reachable.refl _)
        (fun step => step.elim fun y hy => hy.2.reachable.trans (ih y hy.1))
  ⟨fun u v => (reach u).trans (reach v).symm⟩

theorem degree_nb (v : Fin n) : (graph n).degree v = (nb v).card :=
  congrArg Finset.card ((graph n).neighborFinset_eq_filter (v := v))

theorem edges (h : checks n d) : Nat.card (graph n).edgeSet = n :=
  have hcount : (graph n).edgeFinset.card = n :=
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1)
      ((graph n).sum_degrees_eq_twice_card_edges.symm.trans
        ((Finset.sum_congr rfl (fun v _ => degree_nb v)).trans h.2.1))
  Nat.card_eq_fintype_card.trans ((Set.toFinset_card _).symm.trans hcount)

variable {ρ : ℝ}

theorem valid (hρ : 0 < ρ) (h1 : ρ ≤ 1) (hx : param ρ = 1)
    (h : checks n d) (i : Fin d) :
    Barrier (graph n).Adj (demand ρ (graph n)) (block i) :=
  ⟨(h.2.2 i).1, fun v hv enough =>
    have ht : thresh ρ 3 = 2 := by simpa only [hx] using thresh_q hρ h1
    have bound : ((nb v).filter fun u => ¬block i u).card < thresh ρ (nb v).card :=
      ((h.2.2 i).2 v hv).elim
        (fun hv' => lt_of_eq_of_lt hv'.2 (thresh_pos hρ hv'.1))
        (fun hv' => lt_of_eq_of_lt hv'.2 (lt_of_lt_of_eq (Nat.lt_succ_self 1)
          ((congrArg (thresh ρ) hv'.1).trans ht).symm))
    have active := (enough_card (G := graph n) (demand ρ (graph n)) v
      (fun u => ¬block i u)).mp enough
    (not_le_of_gt bound) (by
      simpa only [demand_eq, degree_nb, neighborFinset_eq_filter, nb] using active)⟩

theorem lower [NeZero n] (hρ : 0 < ρ) (h1 : ρ ≤ 1) (hx : param ρ = 1)
    (h : checks n d) :
    ∃ G : SimpleGraph (Fin n), SingleCycle G ∧ ∀ j, Can ρ G j → d ≤ j :=
  transfer_cycle (Fintype.card_fin n) (connected h) (edges h) block
    (fun _ _ _ hi hk => Fin.ext (Eq.trans (Eq.symm hi) hk)) (valid hρ h1 hx h)
end Special

variable {ρ : ℝ}

theorem extra_nine (hρ : 0 < ρ) (h1 : ρ ≤ 1) (hx : param ρ = 1) :
    ∃ G : SimpleGraph (Fin 9), SingleCycle G ∧ ∀ j, Can ρ G j → 3 ≤ j :=
  Special.lower hρ h1 hx Special.check9

theorem extra_twelve (hρ : 0 < ρ) (h1 : ρ ≤ 1) (hx : param ρ = 1) :
    ∃ G : SimpleGraph (Fin 12), SingleCycle G ∧ ∀ j, Can ρ G j → 4 ≤ j :=
  Special.lower hρ h1 hx Special.check12

end P268
