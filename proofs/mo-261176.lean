import OMAStatements.S_mo_261176

-- Problem mo-261176 (https://lefttosolve.com/p/mo-261176)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_261176.main := by
  intro f hf hmono
  exact MeasureTheory.lintegral_iSup hf hmono
