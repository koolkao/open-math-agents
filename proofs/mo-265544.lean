import OMAStatements.S_mo_265544

-- Problem mo-265544 (https://lefttosolve.com/p/mo-265544)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_265544.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  exact ZMod.exists_sq_eq_neg_one_iff
