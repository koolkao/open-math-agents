import OMAStatements.S_mo_476684

-- Problem mo-476684 (https://lefttosolve.com/p/mo-476684)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_476684.main := by
  intro a b
  exact polynomialFunctions_closure_eq_top a b
