import OMAStatements.S_mo_474509

-- Problem mo-474509 (https://lefttosolve.com/p/mo-474509)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_474509.main := by
  intro α β f g hf hg
  exact Function.Embedding.schroeder_bernstein hf hg
