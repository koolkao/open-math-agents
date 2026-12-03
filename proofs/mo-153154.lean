import OMAStatements.S_mo_153154

-- Problem mo-153154 (https://lefttosolve.com/p/mo-153154)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC h
  have hs : 0 ≤ Real.sqrt (n^3) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (n^3) ^ 2 = n^3 := Real.sq_sqrt (by positivity)
  have h1 : (n^2/2)^2 ≤ (C*Real.sqrt (n^3))^2 :=
    pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, hsq] at h1
  have h3 : 0 < n^3 := by positivity
  have h4 : n^3 * n ≤ n^3 * (4 * C^2) := by nlinarith
  exact le_of_mul_le_mul_left h4 h3
