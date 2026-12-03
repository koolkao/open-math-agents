import OMAStatements.S_mo_491598

-- Problem mo-491598 (https://lefttosolve.com/p/mo-491598)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_491598.main := by
  intro E _ _ s hs hc
  exact closure_convexHull_extremePoints hs hc
