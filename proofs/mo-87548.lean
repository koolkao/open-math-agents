import OMAStatements.S_mo_87548

-- Problem mo-87548 (https://lefttosolve.com/p/mo-87548)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_87548.main := by
  intro n
  exact BinaryTree.treesOfNumNodesEq_card_eq_catalan n
