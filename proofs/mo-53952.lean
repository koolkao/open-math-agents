import OMAStatements.S_mo_53952

-- Problem mo-53952 (https://lefttosolve.com/p/mo-53952)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_53952.main := by
  intro K _ _ n I
  exact MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton
