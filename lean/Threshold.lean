import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-! The real parameter and the degree tests for problem 268, §§1, 3 and 6. -/
namespace P268

noncomputable def param (ρ : ℝ) : ℕ := ⌊1 / ρ⌋₊ - 1
noncomputable def thresh (ρ : ℝ) (d : ℕ) : ℕ := ⌈ρ * d⌉₊

variable {ρ : ℝ}

theorem floor_param (hρ : 0 < ρ) (h1 : ρ ≤ 1) :
    ⌊1 / ρ⌋₊ = param ρ + 1 := by
  have h : 1 ≤ ⌊1 / ρ⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hρ, one_mul]
    exact h1
  exact (Nat.sub_add_cancel h).symm

theorem q_eq (hρ : 0 < ρ) (h1 : ρ ≤ 1) :
    ⌊1 / ρ⌋₊ + 1 = param ρ + 2 := by
  rw [floor_param hρ h1]

theorem param_interval (hρ : 0 < ρ) (h1 : ρ ≤ 1) :
    1 / (↑(param ρ + 2) : ℝ) < ρ ∧ ρ ≤ 1 / (↑(param ρ + 1) : ℝ) := by
  constructor
  · apply (one_div_lt (Nat.cast_pos.mpr (Nat.succ_pos _)) hρ).mpr
    change 1 / ρ < (↑(param ρ + 2) : ℝ)
    rw [← q_eq hρ h1, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  · apply (le_one_div hρ (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr
    change (↑(param ρ + 1) : ℝ) ≤ 1 / ρ
    rw [← floor_param hρ h1]
    exact Nat.floor_le (div_pos zero_lt_one hρ).le

theorem q_interval (hρ : 0 < ρ) (h1 : ρ ≤ 1) {q : ℕ} (hq : q = ⌊1 / ρ⌋₊ + 1) :
    q = param ρ + 2 ∧ 1 / (q : ℝ) < ρ ∧ ρ ≤ 1 / (↑(q - 1) : ℝ) := by
  rw [hq, q_eq hρ h1]
  exact ⟨rfl, param_interval hρ h1⟩

/-- The strict test needed by both P268.childDegree and P268.cycleDegree. -/
theorem thresh_degree (hρ : 0 < ρ) (h1 : ρ ≤ 1) (d a : ℕ) (ha : a < thresh ρ d) :
    (param ρ + 1) * a < d := by
  have h := (Nat.lt_ceil.mp ha).trans_le
    (mul_le_mul_of_nonneg_right (param_interval hρ h1).2 (Nat.cast_nonneg d))
  rw [one_div_mul_eq_div, lt_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _)), mul_comm,
    ← Nat.cast_mul] at h
  exact Nat.cast_lt.mp h

theorem thresh_pos (hρ : 0 < ρ) {d : ℕ} (hd : 0 < d) : 0 < thresh ρ d :=
  Nat.ceil_pos.mpr (mul_pos hρ (Nat.cast_pos.mpr hd))

theorem thresh_le (h1 : ρ ≤ 1) (d : ℕ) : thresh ρ d ≤ d :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg d) h1)

theorem thresh_one (hρ : 0 < ρ) (h1 : ρ ≤ 1) : thresh ρ 1 = 1 :=
  le_antisymm (thresh_le h1 1) (thresh_pos hρ (Nat.succ_pos 0))

theorem thresh_q (hρ : 0 < ρ) (h1 : ρ ≤ 1) : thresh ρ (param ρ + 2) = 2 := by
  apply le_antisymm
  · by_contra! h
    have h' := thresh_degree hρ h1 _ 2 h
    rw [Nat.mul_two] at h'
    omega
  · show 1 < thresh ρ (param ρ + 2)
    apply Nat.lt_ceil.mpr
    rw [Nat.cast_one]
    exact (div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))).mp (param_interval hρ h1).1

theorem thresh_two_high (hρ : 0 < ρ) (h1 : ρ ≤ 1) (hx : param ρ = 0) :
    thresh ρ 2 = 2 := by
  simpa only [hx, Nat.zero_add] using thresh_q hρ h1

theorem thresh_two_low (hρ : 0 < ρ) (h1 : ρ ≤ 1) (hx : 0 < param ρ) :
    thresh ρ 2 = 1 := by
  have h := thresh_pos hρ (show 0 < (2 : ℕ) by decide)
  by_contra he
  have h' := thresh_degree hρ h1 2 1 (by omega)
  rw [Nat.mul_one] at h'
  omega

/-- All reciprocal endpoints belong to the interval closed on its right. -/
theorem param_reciprocal (k : ℕ) : param (1 / (k : ℝ)) = k - 1 := by
  rw [param, one_div_one_div, Nat.floor_natCast]

theorem param_one : param 1 = 0 := by
  simpa using param_reciprocal 1

theorem param_half : param (1 / 2) = 1 := by
  simpa using param_reciprocal 2

theorem param_third : param (1 / 3) = 2 := by
  simpa using param_reciprocal 3

end P268
