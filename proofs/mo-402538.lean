import OMAStatements.S_mo_402538

-- Problem mo-402538 (https://lefttosolve.com/p/mo-402538)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_402538.main := by
  intro X _ pool selected hs x y hy hx
  exact le_trans (Metric.infDist_le_infDist_of_subset (Set.subset_insert x selected) hs) (hx y hy)
