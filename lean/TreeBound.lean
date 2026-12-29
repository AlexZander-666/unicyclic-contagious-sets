import Branch
import Specification

/-! Tree upper bound at a leaf. The single responsive child requires a separate
equality test at positive cost. The two exceptional cycle orders never enter here. -/
namespace P268.Branch

variable {x f u b s n k : Nat}

theorem responsiveTight (forest : Forest x 0 1 b s) (hx : 0 < x) (hb : 0 < b) :
    (x+2)*(b+1) ≤ s+1 ∧ (s+1 = (x+2)*(b+1) → b = 1) := by
  have lo := (forest.tight hx).2.1 rfl hb
  rw [Nat.mul_add,Nat.mul_one]
  refine ⟨by omega,?_⟩
  cases forest with
  | @responsive i j a z _ _ _ _ inside tail bound =>
    cases tail
    have ht := inside.tight hx
    have ne : i = 0 → 0 < j := by
      cases inside <;> simp_all
    have low : 0 < i → x ≤ x*i := fun pos => Nat.le_mul_of_pos_right x pos
    have high : 2 ≤ i → x+x ≤ x*i := by
      intro ge
      have hh := Nat.mul_le_mul_left x ge
      rw [Nat.mul_two] at hh
      exact hh
    simp only [Nat.add_zero] at *
    omega

theorem treeCases (hx : 0 < x)
    (cases' : k ≤ 1 ∨ (x+2)*k < n ∨ (k = 2 ∧ n = 2*(x+2))) :
    k ≤ treeTarget x n := by
  have ub := casesToUpper (n := n) (h := k) hx (by unfold Cases; tauto)
  rw [target_delta] at ub
  simp only [show x ≠ 0 by omega, false_and, false_or] at ub
  by_cases ex : x = 1 ∧ (n = 9 ∨ n = 12)
  · obtain ⟨rfl,rfl | rfl⟩ := ex <;> norm_num [treeTarget] <;> omega
  · simpa [ex] using ub

theorem treeBudget (tree : Forest x f u b s) (one : f + u = 1) :
    b + u ≤ treeTarget x (s+1) := by
  have base := tree.basic
  by_cases zero : x = 0
  · subst x
    rw [treeTarget,if_pos rfl]
    omega
  have hx : 0 < x := by omega
  apply treeCases hx
  rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
  · right; left
    simp only [Nat.add_zero] at base ⊢
    omega
  · have hf : f = 0 := by omega
    subst f
    by_cases cost : b = 0
    · left; omega
    have ⟨le,tight⟩ := responsiveTight tree hx (by omega)
    by_cases eq : s+1 = (x+2)*(b+1)
    · have hb := tight eq
      subst b
      right; right
      exact ⟨rfl,eq.trans (Nat.mul_comm _ _)⟩
    · right; left; omega

variable {V : Type} {adj : V → V → Prop} {d : V → Nat} {t : Nat → Nat}

/-- With v the leaf, root the remainder at its sole neighbor w. -/
theorem treeUpper (h : ∀ d a, a < t d → (x+1)*a < d)
    {g : Grove V} {v w : V} (valid : Valid adj d 1 (fun _ => [v]) g)
    (roots : g.roots = [w]) (ad : adj v w) (deg : d v = 1)
    (cover : ∀ z, z ∈ v :: g.nodes) :
    ∃ T : List V, T.length ≤ treeTarget x (g.nodes.length+1) ∧
      ∀ A, Closed adj (t ∘ d) A → Holds A T → ∀ z, A z := by
  obtain ⟨E,S,u,se,eq,tree,work⟩ := childPlan h valid
  rw [roots] at eq se
  have one : E.length+u = 1 := eq.symm
  have budget := treeBudget tree one
  by_cases zero : u = 0
  · subst u
    refine ⟨S,budget,?_⟩
    intro A cl st
    obtain ⟨ae,done⟩ := work A cl st
    have fr : Frame adj d 0 v [w] [] :=
      ⟨rfl,deg,by simp,by simpa using ad⟩
    have size : t (d v) ≤ 1 := by
      by_contra! gt
      have contra := h (d v) 1 gt
      rw [Nat.mul_one,deg] at contra
      omega
    have av := fr.fire cl se (List.nil_sublist _) ae holds_nil (by simp; omega)
    exact fun z => (holds_cons.mpr ⟨av,done av⟩) z (cover z)
  · refine ⟨v :: S,?_,?_⟩
    · rw [List.length_cons]; omega
    · intro A cl st
      obtain ⟨av,s⟩ := holds_cons.mp st
      exact fun z => (holds_cons.mpr ⟨av,(work A cl s).2 av⟩) z (cover z)

end P268.Branch
