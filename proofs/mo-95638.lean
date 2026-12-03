import OMAStatements.S_mo_95638

-- Problem mo-95638 (https://lefttosolve.com/p/mo-95638)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_95638.main := by
  intro K _ _ h
  exact NumberField.abs_discr_gt_two h
