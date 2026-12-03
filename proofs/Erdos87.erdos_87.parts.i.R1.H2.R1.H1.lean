import OMAReductions.R_Erdos87_erdos_87_parts_i_R1_H2_R1

-- Step Erdos87.erdos_87.parts.i.R1.H2.R1.H1: hypothesis H1 of reduction Erdos87.erdos_87.parts.i.R1.H2.R1
-- Credit: @absane

/-!
Given `0 < ε < 1`, take `m = ⌈1/ε⌉₊ + 1 ≥ 2`, so `1 - ε ≤ (m - 1) / m`. The vertex bound
`|V| ≤ (1 - ε)^k R(k)` then gives `m^k |V| ≤ (m - 1)^k R(k)` in `ℕ`, and the integer hypothesis
returns `(m - 1)^k R(k) < m^k R(G)`, i.e. `R(G) > ((m - 1)/m)^k R(k) ≥ (1 - ε)^k R(k)`.
No property of the Ramsey numbers is used.
-/

open Filter SimpleGraph

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R1.H1 := by
  intro h ε hε hε1
  obtain ⟨K, hK⟩ := h (⌈1 / ε⌉₊ + 1) (by
    have : (1 : ℝ) < 1 / ε := by rw [lt_div_iff₀ hε]; linarith
    have := Nat.lt_ceil.mpr (by exact_mod_cast this : ((1 : ℕ) : ℝ) < 1 / ε)
    omega)
  rw [eventually_atTop]
  refine ⟨K, fun k hk V _ G hχ hcl hV => ?_⟩
  set m : ℕ := ⌈1 / ε⌉₊ + 1 with hm
  have hmpos : (0 : ℝ) < m := by positivity
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
  have hεm : 1 ≤ ε * m := by
    have h0 := Nat.le_ceil (1 / ε)
    have h1 : (m : ℝ) = (⌈1 / ε⌉₊ : ℝ) + 1 := by rw [hm]; push_cast; ring
    have h2 : ε * (1 / ε) = 1 := by field_simp
    nlinarith
  have hq : 1 - ε ≤ ((m : ℝ) - 1) / m := by rw [le_div_iff₀ hmpos]; nlinarith
  have hpow : (1 - ε) ^ k ≤ (((m : ℝ) - 1) / m) ^ k :=
    pow_le_pow_left₀ (by linarith) hq k
  have hR0 : (0 : ℝ) ≤ (diagonalRamsey k : ℝ) := Nat.cast_nonneg _
  have hmk : (0 : ℝ) < (m : ℝ) ^ k := pow_pos hmpos k
  have hkey : (((m : ℝ) - 1) / m) ^ k * (diagonalRamsey k : ℝ) * (m : ℝ) ^ k =
      ((m : ℝ) - 1) ^ k * (diagonalRamsey k : ℝ) := by
    rw [div_pow]; field_simp
  have hV' : m ^ k * Fintype.card V ≤ (m - 1) ^ k * diagonalRamsey k := by
    have h1 : (Fintype.card V : ℝ) ≤ (((m : ℝ) - 1) / m) ^ k * (diagonalRamsey k : ℝ) :=
      hV.trans (mul_le_mul_of_nonneg_right hpow hR0)
    have h3 : ((m ^ k * Fintype.card V : ℕ) : ℝ) ≤ (((m - 1) ^ k * diagonalRamsey k : ℕ) : ℝ) := by
      push_cast [hcast]; nlinarith
    exact_mod_cast h3
  have h4 : (((m - 1) ^ k * diagonalRamsey k : ℕ) : ℝ) < ((m ^ k * diagonalGraphRamsey G : ℕ) : ℝ) := by
    exact_mod_cast hK k hk V G hχ hcl hV'
  push_cast [hcast] at h4
  have h5 : (((m : ℝ) - 1) / m) ^ k * (diagonalRamsey k : ℝ) < (diagonalGraphRamsey G : ℝ) := by
    by_contra hc; nlinarith [not_lt.mp hc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow hR0) h5
