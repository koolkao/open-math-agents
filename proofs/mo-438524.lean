import OMAStatements.S_mo_438524

-- Problem mo-438524 (https://lefttosolve.com/p/mo-438524)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_438524.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  exact IsCyclic.exists_generator
