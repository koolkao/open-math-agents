import OMAStatements.S_mo_321550

-- Problem mo-321550 (https://lefttosolve.com/p/mo-321550)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_321550.main := by
  intro f hf ⟨C, hC⟩ z w
  refine hf.apply_eq_apply_of_bounded ?_ z w
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact hC y
