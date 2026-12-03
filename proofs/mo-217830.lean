import OMAStatements.S_mo_217830

-- Problem mo-217830 (https://lefttosolve.com/p/mo-217830)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_217830.main := by
  intro k A h
  have h1 : A.det = (-A).det := by rw [← h, Matrix.det_transpose]
  rw [Matrix.det_neg, Fintype.card_fin, Odd.neg_one_pow ⟨k, rfl⟩] at h1
  linarith
