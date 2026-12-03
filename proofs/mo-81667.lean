import OMAStatements.S_mo_81667

-- Problem mo-81667 (https://lefttosolve.com/p/mo-81667)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_81667.main := by
  intro n
  exact Nat.sum_four_squares n
