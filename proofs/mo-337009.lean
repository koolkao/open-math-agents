import OMAStatements.S_mo_337009

-- Problem mo-337009 (https://lefttosolve.com/p/mo-337009)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_337009.main := by
  intro G H _ _ f g hg hker x y
  obtain ⟨m, rfl⟩ := hker (MonoidHom.mem_ker.mpr (hg x))
  obtain ⟨k, rfl⟩ := hker (MonoidHom.mem_ker.mpr (hg y))
  rw [← map_mul, ← map_mul, mul_comm]
