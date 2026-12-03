import OMAStatements.S_mo_418802

-- Problem mo-418802 (https://lefttosolve.com/p/mo-418802)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_418802.main := by
  intro α F hF
  exact Ultrafilter.exists_le F
