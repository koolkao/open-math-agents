import OMAStatements.S_mo_350566

-- Problem mo-350566 (https://lefttosolve.com/p/mo-350566)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_350566.main := by
  intro k
  simp only
  ring
