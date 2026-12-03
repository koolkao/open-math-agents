import OMAStatements.S_mo_212236

-- Problem mo-212236 (https://lefttosolve.com/p/mo-212236)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_212236.main := by
  intro E _ _ f hc hn hh x
  have h0 : f 0 = 0 := by
    have := hh 0 le_rfl 0
    simpa using this
  have hmid := hc.2 (Set.mem_univ x) (Set.mem_univ (-x)) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hz : (1/2 : ℝ) • x + (1/2 : ℝ) • (-x) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [hz, h0, smul_eq_mul, smul_eq_mul] at hmid
  have h1 := hn x
  have h2 := hn (-x)
  linarith
