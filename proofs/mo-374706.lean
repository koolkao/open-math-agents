import OMAStatements.S_mo_374706

-- Problem mo-374706 (https://lefttosolve.com/p/mo-374706)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_374706.main := by
  intro f hf
  exact Complex.ringHom_eq_id_or_conj_of_continuous hf
