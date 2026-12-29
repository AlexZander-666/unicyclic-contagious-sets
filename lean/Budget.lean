import Std

/-!
# Order bounds for the cost tables of problem 268

This file proves the integer part of the argument. Put x = q - 2, q = floor(1/ρ) + 1.
Forest and Blocks deliberately allow every entry consistent with the one-sided degree
inequalities. Neither the graph decomposition nor the realization of a schedule is assumed
without proof. The graph-level arguments are in the other modules.
-/

namespace P268

/-- A forest of child branches, with f zero differences, u unit differences,
total cost b with the parents available, and total order s. -/
inductive Forest (x : Nat) : Nat → Nat → Nat → Nat → Prop where
  | empty : Forest x 0 0 0 0
  | early {i j a z f u b s : Nat} (inside : Forest x i j a z) (tail : Forest x f u b s) :
      Forest x (f + 1) u (a + b) (z + 1 + s)
  | responsive {i j a z f u b s : Nat} (inside : Forest x i j a z) (tail : Forest x f u b s)
      (bound : x * i ≤ j) : Forest x f (u + 1) (a + b) (z + 1 + s)
  | paid {i j a z f u b s : Nat} (inside : Forest x i j a z) (tail : Forest x f u b s)
      (bound : x * i + x + 1 ≤ j) : Forest x (f + 1) u (a + 1 + b) (z + 1 + s)

/-- Number of roots of type r ≤ 0 or r ≥ 3, of type 2 and of type 1,
followed by the total baseline cost and the number of vertices. -/
inductive Blocks (x : Nat) : Nat → Nat → Nat → Nat → Nat → Prop where
  | empty : Blocks x 0 0 0 0 0
  | early {i j a z m k l b n : Nat} (kids : Forest x i j a z)
      (tail : Blocks x m k l b n) : Blocks x (m+1) k l (a+b) (z+1+n)
  | one {i j a z m k l b n : Nat} (kids : Forest x i j a z)
      (tail : Blocks x m k l b n) (bound : x*i ≤ j+1) :
      Blocks x m k (l+1) (a+b) (z+1+n)
  | two {i j a z m k l b n : Nat} (kids : Forest x i j a z)
      (tail : Blocks x m k l b n) (bound : x*i + x ≤ j) :
      Blocks x m (k+1) l (a+b) (z+1+n)
  | paid {i j a z m k l b n : Nat} (kids : Forest x i j a z)
      (tail : Blocks x m k l b n) (bound : x*i + x + x + 1 ≤ j) :
      Blocks x (m+1) k l (a+1+b) (z+1+n)

variable {x f u b s m k l n : Nat}

/-- The ordinary forest bound, including x = 0. -/
theorem Forest.basic (h : Forest x f u b s) : (x+2)*b + u ≤ s := by
  induction h with
  | empty => simp
  | early | responsive | paid =>
    simp only [Nat.mul_add, Nat.mul_one]
    omega

/-- For positive x, equality forces all paid units to be single units
at zero-difference roots. A positive-cost responsive tree has extra slack. -/
theorem Forest.tight (h : Forest x f u b s) (hx : 0 < x) :
    (x+2)*b + u ≤ s ∧
    (f = 0 → 0 < b → (x+2)*b + u + x ≤ s) ∧
    (s = (x+2)*b + u → b = f) := by
  induction h with
  | empty => simp
  | early =>
    simp only [Nat.mul_add]
    omega
  | @responsive i j a z f u b s inside tail bound ih it =>
    have hmul : 0 < i → x ≤ x*i := fun h ↦ Nat.le_mul_of_pos_right x h
    simp only [Nat.mul_add]
    omega
  | @paid i j a z f u b s inside tail bound ih it =>
    have hi := Nat.le_mul_of_pos_left i hx
    simp only [Nat.mul_add, Nat.mul_one]
    omega

/-- When each child has one external parent, the degree test for a root needing
f+1 or f+2 supporters is exactly the lower bound needed for Forest. -/
theorem childDegree (x f u a : Nat) (h : (x+1)*(f+a) < f+u+1) :
    x*f + (x+1)*a ≤ u := by
  rw [Nat.mul_add, Nat.add_mul x 1 f, Nat.one_mul] at h
  omega

/-- A cycle root has two external contacts. -/
theorem cycleDegree (x f u a : Nat) (h : (x+1)*(f+a) < f+u+2) :
    x*f + (x+1)*a ≤ u+1 := by
  rw [Nat.mul_add, Nat.add_mul x 1 f, Nat.one_mul] at h
  omega

/-- Per-block inequalities for a residual threshold of one. -/
theorem oneSlack (h : Forest x f u b s) (hx : 0 < x) (hu : x*f ≤ u+1) :
    (x+2)*b + 1 ≤ s+1 ∧
    (0 < b → (x+2)*b + x ≤ s+1) ∧
    (s+1 = (x+2)*b + x → b ≤ 1) ∧
    (s = (x+2)*b → b ≤ 1) := by
  have ht := h.tight hx
  have hmul : 0 < f → x ≤ x*f := fun hf ↦ Nat.le_mul_of_pos_right x hf
  have htwo : 2 ≤ f → x+x ≤ x*f := by
    intro hf
    have hh := Nat.mul_le_mul_left x hf
    rw [Nat.mul_two] at hh
    exact hh
  omega

/-- The minimum slack for a residual threshold of two excludes all branch costs. -/
theorem twoSlack (h : Forest x f u b s) (hx : 0 < x) (hu : x*f + x ≤ u) :
    (x+2)*b + (x+1) ≤ s+1 ∧ (s+1 = (x+2)*b + (x+1) → b = 0) := by
  have ht := h.tight hx
  have hf := Nat.le_mul_of_pos_left f hx
  omega

/-- The case x = 0 only needs one unit for every non-anchor. -/
theorem Blocks.high (h : Blocks 0 m k l b n) : 2*b + k+l ≤ n := by
  induction h with
  | empty => decide
  | early kids _ ih | one kids _ _ ih | two kids _ _ ih | paid kids _ _ ih =>
    have ht := kids.basic
    simp only [Nat.zero_add, Nat.zero_mul] at *
    omega

/-- Combined invariants for all lists of cycle roots. -/
def Estimates (x m k l b n : Nat) : Prop :=
  (x+2)*b + m + (x+1)*k + l ≤ n ∧
  (m = 0 → n = (x+2)*b + (x+1)*k + l → b ≤ l) ∧
  (m = 0 → k = 0 → 0 < b → (x+2)*b + l + x ≤ n+1) ∧
  (m = 0 → k = 0 → 1 < b → 1 < x → (x+2)*b + l + x ≤ n)

/-- Summing lower bounds, retaining the two equality tests. -/
theorem Blocks.low (h : Blocks x m k l b n) (hx : 0 < x) : Estimates x m k l b n := by
  induction h with
  | empty => simp [Estimates]
  | early kids _ ih =>
    have ht := kids.basic
    simp only [Estimates, Nat.mul_add] at ih ⊢
    omega
  | one kids _ bound ih =>
    have ht := oneSlack kids hx bound
    simp only [Estimates, Nat.mul_add] at ih ⊢
    omega
  | two kids _ bound ih =>
    have ht := twoSlack kids hx bound
    simp only [Estimates, Nat.mul_add, Nat.mul_one] at ih ⊢
    omega
  | paid kids _ bound ih =>
    have ht := kids.basic
    simp only [Estimates, Nat.mul_add, Nat.mul_one] at ih ⊢
    omega

/-- Cost of the alternating schedule. For x=0 use a vertex cover of non-anchors. -/
def cost (x m k l b : Nat) : Nat :=
  if x = 0 then b + (k+l+1)/2
  else if 0 < m then b+k/2
  else if k = 0 then b+1
  else b+(k+1)/2

/-- The four ways the schedule can fit in a graph of order n at q=x+2 ≥ 3. -/
def Cases (x n h : Nat) : Prop :=
  h ≤ 1 ∨ (x+2)*h < n ∨
  (h = 2 ∧ n = 2*(x+2)) ∨
  (x = 1 ∧ ((n = 9 ∧ h = 3) ∨ (n = 12 ∧ h = 4)))

theorem allOne (hx : 0 < x) (hl : 3 ≤ l) (he : Estimates x 0 0 l b n) :
    Cases x n (b+1) := by
  have hbound := he.2.2.1 rfl rfl
  have hsecond := he.2.2.2 rfl rfl
  have heq := he.2.1 rfl
  simp only [Nat.mul_zero, Nat.add_zero] at heq
  by_cases hb : b = 0
  · exact Or.inl (by omega)
  by_cases small : (x+2)*(b+1) < n
  · exact Or.inr (Or.inl small)
  rw [Nat.mul_add, Nat.mul_one] at small
  have hl3 : l = 3 := by omega
  have hn : n = (x+2)*b + (x+2) := by omega
  by_cases hb1 : b = 1
  · right; right; left
    subst b
    rw [Nat.mul_one] at hn
    omega
  have hx1 : x = 1 := by omega
  subst x
  right; right; right
  omega

/-- With an anchor there is always at least one unused vertex. -/
theorem anchored (_hx : 0 < x) (hm : 0 < m) (he : Estimates x m k l b n) :
    (x+2)*(b+k/2) < n := by
  have h := he.1
  have ha := Nat.mul_le_mul_left (x+1) (show k/2+k/2 ≤ k by omega)
  rw [Nat.mul_add] at ha
  rw [Nat.mul_add, Nat.add_mul x 2 (k/2)]
  rw [Nat.add_mul x 1 (k/2), Nat.one_mul] at ha
  omega

/-- Without anchors, alternating payment around at least one two-root.
Odd numbers of two-roots have exactly one possible tight triple. -/
theorem freeCycle (hx : 0 < x) (hk : 0 < k) (hc : 3 ≤ k+l)
    (he : Estimates x 0 k l b n) : Cases x n (b+(k+1)/2) := by
  obtain ⟨a, ha⟩ : ∃ a : Nat, k = a+a ∨ k = a+a+1 := ⟨k/2, by omega⟩
  rcases ha with rfl | rfl
  · right; left
    have he' := he.1
    have ha' := Nat.le_mul_of_pos_left a hx
    rw [show (a+a+1)/2 = a by omega, Nat.mul_add, Nat.add_mul x 2 a]
    rw [Nat.mul_add, Nat.add_mul x 1 a, Nat.one_mul] at he'
    omega
  · rw [show (a+a+1+1)/2 = a+1 by omega]
    by_cases good : (x+2)*(b+(a+1)) < n
    · exact Or.inr (Or.inl good)
    have he' := he.1
    have hm : 0 < a → x ≤ x*a := fun h ↦ Nat.le_mul_of_pos_right x h
    have ha' := Nat.le_mul_of_pos_left a hx
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_mul x 2 a] at good
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_mul x 1 a, Nat.one_mul] at he'
    have hx1 : x = 1 := by omega
    have ha1 : a = 1 := by omega
    have hl : l = 0 := by omega
    subst x a l
    have hb := he.2.1
    right; right; left
    omega

/-- The proposed extremal function, with x = floor(1/ρ) - 1. -/
def target (x n : Nat) : Nat :=
  if x = 0 then (n+1)/2
  else if x = 1 ∧ (n = 9 ∨ n = 12) then n/3
  else if n < 2*(x+2) then 1
  else if n ≤ 3*(x+2) then 2
  else (n-1)/(x+2)

theorem casesToUpper {h : Nat} (hx : 0 < x) (hc : Cases x n h) : h ≤ target x n := by
  unfold target
  rw [if_neg (by omega : ¬ x = 0)]
  unfold Cases at hc
  split
  · rename_i ex
    obtain ⟨rfl, _⟩ := ex
    omega
  have h2 : 2 ≤ h → 2*(x+2) ≤ (x+2)*h := by
    intro h'
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ h'
  have h3 : 3 ≤ h → 3*(x+2) ≤ (x+2)*h := by
    intro h'
    rw [Nat.mul_comm 3]
    exact Nat.mul_le_mul_left _ h'
  split
  · omega
  split
  · omega
  rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm h]
  have h1 : h ≤ 1 → (x+2)*h ≤ x+2 := by
    intro h'
    have bound := Nat.mul_le_mul_left (x+2) h'
    rw [Nat.mul_one] at bound
    exact bound
  omega

/-- Every admitted collection of blocks of cycle length at least three
has alternating-schedule budget at most the proposed answer. -/
theorem scheduleBound (h : Blocks x m k l b n) (hc : 3 ≤ m+k+l) :
    cost x m k l b ≤ target x n := by
  by_cases hz : x = 0
  · subst x
    have hs := h.high
    simp only [cost, target, ite_true]
    omega
  have hx : 0 < x := by omega
  have he := h.low hx
  apply casesToUpper hx
  rw [cost, if_neg hz]
  split
  · rename_i hm
    exact Or.inr (Or.inl (anchored hx hm he))
  · rename_i hm
    have hzero : m = 0 := by omega
    subst m
    split
    · rename_i hk
      subst k
      exact allOne hx (by omega) he
    · exact freeCycle hx (by omega) (by omega) he

/-- A branch is described by its parent-first cost and a Boolean surcharge. -/
structure Charge where
  base : Nat
  extra : Bool

/-- Minimum cost ignoring the order of children. -/
def total : List Charge → Nat
  | [] => 0
  | a :: xs => a.base + total xs

/-- Number of branches whose root can be placed first at no extra cost. -/
def free : List Charge → Nat
  | [] => 0
  | a :: xs => (if a.extra then 0 else 1) + free xs

/-- Choose earlier and later children. Indices record the number earlier and the bill. -/
inductive Plan : List Charge → Nat → Nat → Prop where
  | nil : Plan [] 0 0
  | later {xs : List Charge} {j p : Nat} (a : Charge) (r : Plan xs j p) :
      Plan (a::xs) j (a.base + p)
  | earlier {xs : List Charge} {j p : Nat} (a : Charge) (r : Plan xs j p) :
      Plan (a::xs) (j+1) (a.base + (if a.extra then 1 else 0) + p)

/-- Placing all free children earlier realizes the base cost. -/
theorem basePlan (xs : List Charge) : Plan xs (free xs) (total xs) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases a with
    | mk b d =>
      cases d
      · simpa [free, total, Nat.add_comm] using Plan.earlier ⟨b,false⟩ ih
      · simpa [free, total] using Plan.later ⟨b,true⟩ ih

theorem Plan.lower {xs : List Charge} {j p : Nat} (r : Plan xs j p) :
    total xs ≤ p ∧ (p = total xs → j ≤ free xs) := by
  induction r with
  | nil => simp [total,free]
  | later a _ ih | earlier a _ ih =>
    simp only [total,free]
    split <;> omega

/-- A feasible reduced bill pays the root or supplies enough earlier neighbors. -/
def Feasible (xs : List Charge) (t i c : Nat) : Prop :=
  ∃ j p, Plan xs j p ∧ (c = p+1 ∨ (c = p ∧ t ≤ i+j))

/-- Local optimal charge for i supplied exterior neighbors. -/
def entry (xs : List Charge) (t i : Nat) : Nat :=
  total xs + if t ≤ i + free xs then 0 else 1

theorem optimalEntry (xs : List Charge) (t i : Nat) :
    Feasible xs t i (entry xs t i) ∧ ∀ c, Feasible xs t i c → entry xs t i ≤ c := by
  constructor
  · refine ⟨free xs, total xs, basePlan xs, ?_⟩
    unfold entry
    split <;> omega
  · rintro c ⟨j,p,r,h⟩
    have hl := r.lower
    unfold entry
    split <;> omega

theorem entryDiff (xs : List Charge) (t : Nat) :
    entry xs t 0 = entry xs t 1 + if t = free xs + 1 then 1 else 0 := by
  unfold entry
  split <;> split <;> split <;> omega

end P268
