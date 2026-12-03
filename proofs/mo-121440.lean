import OMAStatements.S_mo_121440

-- Problem mo-121440 (https://lefttosolve.com/p/mo-121440)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_121440.main := by
  have h1 : Module.finrank ℂ ((Fin 2 → ℂ) × (Fin 3 → ℂ)) = 5 := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have h2 : Module.finrank ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 3 → ℂ)) = 6 := by
    rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, Module.finrank_fin_fun]
  refine ⟨h1, h2, ?_⟩
  rintro ⟨e⟩
  have := e.finrank_eq
  rw [h1, h2] at this
  omega
