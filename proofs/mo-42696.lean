import OMAStatements.S_mo_42696

-- Problem mo-42696 (https://lefttosolve.com/p/mo-42696)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_42696.main := by
  intro n x
  exact Polynomial.bernoulli_eval_one_add n x
