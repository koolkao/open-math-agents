import OMAStatements.S_mo_378574

-- Problem mo-378574 (https://lefttosolve.com/p/mo-378574)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_378574.main := by
  intro s hs _
  exact riemannZeta_ne_zero_of_one_le_re hs
