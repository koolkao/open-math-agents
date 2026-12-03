import OMAStatements.S_mo_451506

-- Problem mo-451506 (https://lefttosolve.com/p/mo-451506)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_451506.main := by
  intro v
  exact GenContFract.terminates_iff_rat v
