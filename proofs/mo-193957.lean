import OMAStatements.S_mo_193957

-- Problem mo-193957 (https://lefttosolve.com/p/mo-193957)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_193957.main := by
  intro g _ htop
  rw [← Subgroup.zpowers_eq_closure] at htop
  have ha : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.zpowers g := by rw [htop]; exact Subgroup.mem_top _
  have hb : Equiv.swap (1 : Fin 3) 2 ∈ Subgroup.zpowers g := by rw [htop]; exact Subgroup.mem_top _
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp ha
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hb
  have hcomm : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
      = Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by
    rw [← hi, ← hj]
    exact zpow_mul_comm g i j
  revert hcomm
  decide
