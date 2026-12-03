import OMAStatements.S_mo_314439

-- Problem mo-314439 (https://lefttosolve.com/p/mo-314439)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_314439.main := by
  intro X d d' A B r p hA hB h
  constructor
  · intro x hx
    have hx' : d p x < r / B := hx
    rw [lt_div_iff₀ hB] at hx'
    have := (h p x).2
    show d' p x < r
    linarith
  · intro x hx
    have hx' : d' p x < r := hx
    show d p x < r / A
    rw [lt_div_iff₀ hA]
    have := (h p x).1
    linarith
