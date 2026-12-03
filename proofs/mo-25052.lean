import OMAStatements.S_mo_25052

-- Problem mo-25052 (https://lefttosolve.com/p/mo-25052)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_25052.main := by
  intro n s
  exact convexHull_eq_union
