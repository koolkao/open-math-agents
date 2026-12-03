import OMAStatements.S_mo_110960

-- Problem mo-110960 (https://lefttosolve.com/p/mo-110960)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_110960.main := by
  intro F G δ h a b c d
  have h1 := abs_le.mp (h b d)
  have h2 := abs_le.mp (h a d)
  have h3 := abs_le.mp (h b c)
  have h4 := abs_le.mp (h a c)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
