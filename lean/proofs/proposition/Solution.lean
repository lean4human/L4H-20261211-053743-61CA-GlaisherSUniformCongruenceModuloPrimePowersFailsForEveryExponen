import Mathlib
import Target

/-! Witness p = 5, n = 2: binom(10,5) = 252, and 252 < 625 ≤ 5^e, so 252 is not congruent to 2 modulo 5^e. -/

theorem wishpool_solution : wishpool_target_prop := by
  intro e he
  have hpow : 625 ≤ 5 ^ e := by
    calc (625 : ℕ) = 5 ^ 4 := by norm_num
      _ ≤ 5 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hc : Nat.choose 10 5 = 252 := by decide
  refine ⟨?_, ?_⟩
  · rw [hc]
    exact Nat.mod_eq_of_lt (by omega)
  · intro h
    have h2 := h 5 (by norm_num) le_rfl 2 (by norm_num)
    have h3 : Nat.choose 10 5 % 5 ^ e = 2 % 5 ^ e := h2
    rw [hc, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
    omega
