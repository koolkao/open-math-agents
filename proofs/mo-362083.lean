import OMAStatements.S_mo_362083

-- Problem mo-362083 (https://lefttosolve.com/p/mo-362083)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_362083.main := by
  have h1 : Real.exp (-Real.log 2) = (1 : ℝ) / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num
  have h2 : -(2 : ℝ) * (Real.exp (-Real.log 2) - 1) = 1 := by
    rw [h1]
    norm_num
  refine ⟨h1, by rw [h2], ?_⟩
  rw [h2, ← Real.exp_add]
  have h3 : (-1 : ℝ) + 1 = 0 := by norm_num
  rw [h3, Real.exp_zero]
  have h4 : Real.exp (-2) < 1 := by
    have h5 := Real.exp_lt_exp.mpr (by norm_num : (-2:ℝ) < 0)
    rwa [Real.exp_zero] at h5
  exact ne_of_gt h4
