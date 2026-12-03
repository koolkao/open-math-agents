import OMAStatements.S_mo_421132

-- Problem mo-421132 (https://lefttosolve.com/p/mo-421132)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_421132.main := by
  intro E _ _ p f
  exact exists_extension_norm_eq p f
