import Mathlib

theorem no_sq_eq_two_sq : ∀ a b : ℕ, a ^ 2 = 2 * b ^ 2 → b = 0 := by
  intro a b
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    intro h
    have ha : 2 ∣ a := by
      have h2 : 2 ∣ a^2 := ⟨b^2, h⟩
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2 -- p.Prime → p ∣ m ^ n → p ∣ m
    obtain ⟨c, rfl⟩ := ha
    have hb : b ^ 2 = 2 * c ^ 2 := by nlinarith [h]  -- nlinarith: linear arithmetic in ℕ
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc
      simpa using hb
    · have hbc : b < 2 * c := by
        by_contra hcon
        push Not at hcon
        have := Nat.pow_le_pow_left hcon 2
        nlinarith
      exact absurd (ih b hbc c hb) (by omega)

/--
theorem sqrt_two_irrational : (√2 ∈ Set.range (fun q : ℚ => (q : ℝ))) → False := by
-/
theorem sqrt_two_irrational : Irrational (Real.sqrt 2) := by
  rintro ⟨q, hq⟩
  have hq2   : (q : ℝ) ^ 2 = 2 := by
    rw [hq]
    exact Real.sq_sqrt (by norm_num)
  have hq2'  : q ^ 2 = 2 := by exact_mod_cast hq2
  have hden  : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have key   : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    rw [← Rat.num_div_den q] at hq2'
    field_simp at hq2'
    linarith
  have keyZ  : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast key
  have keyN  : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs keyZ
  have h0    : q.den = 0 := no_sq_eq_two_sq _ _ keyN
  have hpos  : 0 < q.den := q.den_pos
  omega

/-- The Mathlib one-liner, for comparison. -/
example : Irrational (Real.sqrt 2) := irrational_sqrt_two
