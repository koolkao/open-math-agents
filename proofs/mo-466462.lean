import OMAStatements.S_mo_466462

-- Problem: Asymptotics of $\vartheta(x+y)-\vartheta(x)$, where $\vartheta$ is the Chebyshev function, when $y\in[x^\alpha, x]$ for some $\alpha\in(0,1)$
-- Upstream: formal-conjectures statements/mo-466462.lean:0 (declaration OMA.S_mo_466462.main)
-- Credit: @koolkao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_466462.main := by
  intro n
  exact primorial_le_four_pow n

