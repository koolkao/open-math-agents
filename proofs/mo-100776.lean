import OMAStatements.S_mo_100776

-- Problem mo-100776 (https://lefttosolve.com/p/mo-100776)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_100776.main := by
  intro f hf
  exact Complex.exists_root hf
