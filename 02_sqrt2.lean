import Mathlib

/-!
# √2 is irrational

Elementary proof by infinite descent:
1. Arithmetic core (in ℕ): if a² = 2b², then b = 0.
2. Bridge (ℝ → ℚ → ℤ → ℕ): a rational q with q = √2 gives
   num² = 2·den² with den ≠ 0, contradicting step 1.

(Mathlib already has this as `irrational_sqrt_two`; see the end of the file.)
-/

/-- Step 1: the only natural solution of a² = 2b² has b = 0 (infinite descent). -/
theorem no_sq_eq_two_sq : ∀ a b : ℕ, a ^ 2 = 2 * b ^ 2 → b = 0 := by
  intro a b
  -- strong induction on a, for all b simultaneously
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    intro h
    -- (i) 2 ∣ a², and 2 is prime, so 2 ∣ a
    have ha : 2 ∣ a := by
      have h2 : 2 ∣ a ^ 2 := ⟨b ^ 2, h⟩
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2 -- p.Prime → p ∣ m ^ n → p ∣ m
    -- (ii) write a = 2c
    obtain ⟨c, rfl⟩ := ha
    -- (iii) then 4c² = 2b², i.e. b² = 2c²: a smaller solution
    have hb : b ^ 2 = 2 * c ^ 2 := by nlinarith [h] -- nlinarith: linear arithmetic in ℕ, ℤ, ℚ, ℝ
    rcases Nat.eq_zero_or_pos c with hc | hc
    · -- c = 0 forces b = 0
      subst hc
      simpa using hb
    · -- c > 0: then b < 2c, so the induction hypothesis applies to (b, c)
      have hbc : b < 2 * c := by
        by_contra hcon
        push_neg at hcon
        have := Nat.pow_le_pow_left hcon 2
        nlinarith
      -- IH gives c = 0, contradicting c > 0
      exact absurd (ih b hbc c hb) (by omega)

/-- Step 2: √2 is irrational. -/
theorem sqrt_two_irrational : Irrational (Real.sqrt 2) := by
  -- `Irrational x` means x is not in the range of ℚ → ℝ
  rintro ⟨q, hq⟩
  -- (i) square both sides: q² = 2 in ℝ, then in ℚ
  have hq2 : (q : ℝ) ^ 2 = 2 := by
    rw [hq]
    exact Real.sq_sqrt (by norm_num)
  have hq2' : q ^ 2 = 2 := by exact_mod_cast hq2
  -- (ii) clear denominators: num² = 2·den² in ℚ, then in ℤ
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have key : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    rw [← Rat.num_div_den q] at hq2'
    field_simp at hq2'
    linarith
  have keyZ : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast key
  -- (iii) pass to ℕ via the absolute value of the numerator
  have keyN : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs keyZ
  -- (iv) Step 1 gives den = 0, but denominators are positive
  have h0 := no_sq_eq_two_sq _ _ keyN
  have hpos := q.den_pos
  omega

/-- The Mathlib one-liner, for comparison. -/
example : Irrational (Real.sqrt 2) := irrational_sqrt_two
