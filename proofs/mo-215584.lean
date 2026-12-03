import OMAStatements.S_mo_215584

-- Problem mo-215584 (https://lefttosolve.com/p/mo-215584)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_215584.main := by
  intro n K hs hc
  exact closure_convexHull_extremePoints hs hc
