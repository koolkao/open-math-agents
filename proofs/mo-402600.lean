import OMAStatements.S_mo_402600

-- Problem mo-402600 (https://lefttosolve.com/p/mo-402600)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_402600.main := by
  intro a b ha hb
  exact jacobiSym.quadratic_reciprocity ha hb
