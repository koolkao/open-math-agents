import OMAStatements.S_mo_397320

-- Problem mo-397320 (https://lefttosolve.com/p/mo-397320)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_397320.main := by
  intro V _ G _ hG
  exact hG.card_edgeFinset
