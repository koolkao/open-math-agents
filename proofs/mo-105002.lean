import OMAStatements.S_mo_105002

-- Problem mo-105002 (https://lefttosolve.com/p/mo-105002)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_105002.main := by
  intro k _ _ n I
  exact MvPolynomial.vanishingIdeal_zeroLocus_eq_radical I
