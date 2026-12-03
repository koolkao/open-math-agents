import OMAStatements.S_mo_29586

-- Problem mo-29586 (https://lefttosolve.com/p/mo-29586)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_29586.main := by
  intro V _ _ G _ x
  exact G.lapMatrix_mulVec_eq_zero_iff_forall_reachable
