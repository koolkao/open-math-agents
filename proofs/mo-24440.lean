import OMAStatements.S_mo_24440

-- Problem mo-24440 (https://lefttosolve.com/p/mo-24440)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_24440.main := by
  intro E _ _ _ n T hT hn
  exact ⟨hT.eigenvectorBasis hn, hT.eigenvalues hn, fun i => hT.apply_eigenvectorBasis hn i⟩
