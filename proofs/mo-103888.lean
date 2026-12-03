import OMAStatements.S_mo_103888

-- Problem mo-103888 (https://lefttosolve.com/p/mo-103888)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_103888.main := by
  simp only [Real.dist_eq]
  norm_num [abs_of_nonneg, abs_of_neg]
