import OMAStatements.S_mo_450922

-- Problem mo-450922 (https://lefttosolve.com/p/mo-450922)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_450922.main := by
  intro n
  exact catalan_eq_centralBinom_div n
