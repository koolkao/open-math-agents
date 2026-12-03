import OMAStatements.S_mo_39872

-- Problem mo-39872 (https://lefttosolve.com/p/mo-39872)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_39872.main := by
  intro R _ _ _
  infer_instance
