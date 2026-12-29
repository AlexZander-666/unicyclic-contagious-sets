import Activation
import Budget
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite

/- Original vertex domain is finite. Equal edge sets identify rotations and reversal.
   The predicate uses neither an edge-count surrogate nor a given rooted decomposition. -/
namespace P268
open SimpleGraph
variable {n : ℕ}

def SingleCycle (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ ∃ (v : Fin n) (c : G.Walk v v), c.IsCycle ∧
    ∀ (u : Fin n) (d : G.Walk u u), d.IsCycle → ∀ e, e ∈ d.edges ↔ e ∈ c.edges

noncomputable def demand (ρ : ℝ) (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  ⌈ρ * (Nat.card (G.neighborSet v) : ℝ)⌉₊

def Can (ρ : ℝ) (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ seeds : List (Fin n), seeds.Nodup ∧ seeds.length ≤ k ∧ Wins G.Adj (demand ρ G) seeds

def Sharp (P : SimpleGraph (Fin n) → Prop) (ρ : ℝ) (k : ℕ) : Prop :=
  (∀ G, P G → Can ρ G k) ∧
  ∃ G, P G ∧ Can ρ G k ∧ ∀ j, Can ρ G j → k ≤ j

def treeTarget (x n : ℕ) : ℕ :=
  if x = 0 then n/2
  else if n < 2*(x+2) then 1
  else if n ≤ 3*(x+2) then 2
  else (n-1)/(x+2)

def Claim : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
    let x := ⌊1/ρ⌋₊ - 1
    Sharp (@SingleCycle n) ρ (target x n) ∧
    Sharp (fun G : SimpleGraph (Fin n) => G.IsTree) ρ (treeTarget x n)

theorem target_delta (x n : ℕ) :
    target x n = treeTarget x n +
      if (x = 0 ∧ n % 2 = 1) ∨ (x = 1 ∧ (n = 9 ∨ n = 12)) then 1 else 0 := by
  unfold treeTarget target
  by_cases hx : x = 0
  · rw [if_pos hx, if_pos hx]
    split <;> omega
  rw [if_neg hx, if_neg hx]
  by_cases he : x = 1 ∧ (n = 9 ∨ n = 12)
  · obtain ⟨rfl, rfl | rfl⟩ := he <;> decide
  rw [if_neg he, if_neg (by tauto : ¬((x = 0 ∧ n % 2 = 1) ∨ (x = 1 ∧ (n = 9 ∨ n = 12))))]
  simp
end P268
