import OMAStatements.S_mo_307279

-- Problem mo-307279 (https://lefttosolve.com/p/mo-307279)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_307279.main := by
  intro G V _ _ _ _ _ ρ
  exact ⟨ρ.averageMap, ρ.averageMap_invariant, ρ.averageMap_id⟩
