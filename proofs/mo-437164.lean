import OMAStatements.S_mo_437164

-- Problem mo-437164 (https://lefttosolve.com/p/mo-437164)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_437164.main := by
  intro n f
  exact Module.End.exists_isNilpotent_isSemisimple
