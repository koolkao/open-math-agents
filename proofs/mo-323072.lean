import OMAStatements.S_mo_323072

-- Problem mo-323072 (https://lefttosolve.com/p/mo-323072)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_323072.main := by
  intro K _ _ h
  exact NumberField.abs_discr_ge h
