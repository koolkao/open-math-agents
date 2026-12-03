import OMAStatements.S_mo_92455

-- Problem mo-92455 (https://lefttosolve.com/p/mo-92455)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_92455.main := by
  intro X Y _ _
  refine ⟨⟨fun p => (ContinuousMap.fst.comp p, ContinuousMap.snd.comp p),
    fun q => q.1.prodMk q.2, fun p => ?_, fun q => ?_⟩, fun p t => ?_⟩
  · ext t <;> rfl
  · ext t <;> rfl
  · rfl
