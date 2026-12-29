import Upper
import High
import Extra
import Stars
namespace P268
open SimpleGraph
variable {n : ℕ} {ρ : ℝ}

theorem ordinary (hn : 3 ≤ n) (pos : 0 < ρ) (le : ρ ≤ 1) (low : 0 < param ρ) :
    (∃ H : SimpleGraph (Fin n), SingleCycle H ∧ ∀ j, Can ρ H j → treeTarget (param ρ) n ≤ j) ∧
    (∃ H : SimpleGraph (Fin n), H.IsTree ∧ ∀ j, Can ρ H j → treeTarget (param ρ) n ≤ j) := by
  unfold treeTarget
  rw [if_neg (by omega : ¬param ρ = 0)]
  by_cases small : n < 2*(param ρ+2)
  · rw [if_pos small]
    exact ⟨one_cycle hn pos,one_tree hn pos⟩
  rw [if_neg small]
  by_cases mid : n ≤ 3*(param ρ+2)
  · rw [if_pos mid]
    by_cases dbl : n = 2*(param ρ+2)
    · exact double_lower pos le low dbl
    exact stars_lower (a:=n-2*(param ρ+2)-1) pos le low le_rfl (by omega)
  rw [if_neg mid]
  have hd : 2 ≤ (n-1)/(param ρ+2) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  apply stars_lower (a:=(n-1)%(param ρ+2)) pos le low hd
  have eq := Nat.div_add_mod (n-1) (param ρ+2)
  rw [Nat.mul_comm] at eq
  omega

theorem extremal : Claim := by
  intro n hn ρ pos le
  change Sharp (@SingleCycle n) ρ (target (param ρ) n) ∧
    Sharp (fun G : SimpleGraph (Fin n) => G.IsTree) ρ (treeTarget (param ρ) n)
  have u : ∀ G : SimpleGraph (Fin n), SingleCycle G → Can ρ G (target (param ρ) n) :=
    fun _ => upper pos le
  have t : ∀ G : SimpleGraph (Fin n), G.IsTree → Can ρ G (treeTarget (param ρ) n) :=
    fun _ => upperTree hn pos le
  suffices lower :
      (∃ G : SimpleGraph (Fin n), SingleCycle G ∧ ∀ j, Can ρ G j → target (param ρ) n ≤ j) ∧
      (∃ G : SimpleGraph (Fin n), G.IsTree ∧ ∀ j, Can ρ G j → treeTarget (param ρ) n ≤ j) by
    obtain ⟨⟨G,hG,a⟩,⟨H,hH,b⟩⟩ := lower
    exact ⟨⟨u,G,hG,u G hG,a⟩,⟨t,H,hH,t H hH,b⟩⟩
  by_cases hx : param ρ = 0
  · rw [hx]
    exact ⟨high_cycle hn pos le hx,high_tree hn pos le hx⟩
  obtain ⟨a,b⟩ := ordinary hn pos le (by omega)
  refine ⟨?_,b⟩
  by_cases special : param ρ = 1 ∧ (n = 9 ∨ n = 12)
  · obtain ⟨h,rfl|rfl⟩ := special
    · rw [h]; exact extra_nine pos le h
    · rw [h]; exact extra_twelve pos le h
  rw [target_delta, if_neg (by tauto : ¬ ((param ρ = 0 ∧ n % 2 = 1) ∨
    (param ρ = 1 ∧ (n = 9 ∨ n = 12)))), Nat.add_zero]
  exact a
end P268
