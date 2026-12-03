import OMAStatements.S_mo_56144

-- Problem mo-56144 (https://lefttosolve.com/p/mo-56144)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_56144.main := by
  intro q _ a ha n
  exact Nat.forall_exists_prime_gt_and_eq_mod ha n
