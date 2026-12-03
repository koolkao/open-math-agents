import OMAStatements.S_mo_513908

-- Problem mo-513908 (https://lefttosolve.com/p/mo-513908)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_513908.main := by
  intro E _ _ _ n T hT hn
  refine ⟨hT.eigenvectorBasis hn, hT.eigenvalues hn, fun i => ?_⟩
  have h := hT.apply_eigenvectorBasis hn i
  simpa using h
