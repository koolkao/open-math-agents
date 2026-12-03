import OMAStatements.S_mo_490942

-- Problem mo-490942 (https://lefttosolve.com/p/mo-490942)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_490942.main := by
  intro f hf
  exact MeasureTheory.lintegral_lintegral_swap hf
