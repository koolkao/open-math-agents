import OMAStatements.S_mo_370748
import Mathlib

/-!
MathOverflow 370748 (answer by Martin Rubey). Induction on the composition, written in
increasing eigenvalue order `c = (b, ...)` where `b` is the multiplicity of `0`:
* `(b+1, rest)`: add an isolated vertex to a graph for `(b, rest)`;
* `(1, d)`: take the complement of a graph for `(y+1, z)` where `d.reverse = y :: z`, using
  `L(Gᶜ) = nI - J - L(G)`.
Both steps rest on one lemma: if every row of `A` sums to `0`, then
`charpoly A = charpoly (red A) * X`, where `red A i j = A i j - A last j` on the first `m` indices
(conjugate by the matrix whose last column is all ones).
-/

namespace OMA.P370748

open Polynomial Matrix

/-- The reduced matrix: drop the last index after subtracting the last row. -/
def red {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => A i.castSucc j.castSucc - A (Fin.last m) j.castSucc

theorem charpoly_red {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (h : ∀ i, ∑ j, A i j = 0) : A.charpoly = (red A).charpoly * X := by
  set e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
  have h1 : A.charpoly = (A.submatrix e e).charpoly := by
    rw [← charpoly_reindex e.symm A]; rfl
  set M := A.submatrix e e with hM
  have hrow : ∀ r, ∑ k : Fin m, M r (Sum.inl k) + M r (Sum.inr 0) = 0 := by
    intro r
    have := h (e r)
    rw [← this, Fin.sum_univ_castSucc]
    simp [M, e]
    rfl
  let ones : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun _ _ => 1
  let P : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ := fromBlocks 1 ones 0 1
  let Q : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ := fromBlocks 1 (-ones) 0 1
  have hPQ : P * Q = 1 := by
    simp [P, Q, fromBlocks_multiply, ← fromBlocks_one]
  have h2 : M.charpoly = (Q * M * P).charpoly := by
    rw [Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  have hB : Q * M * P = fromBlocks (red A) 0 (M.toBlocks₂₁) 0 := by
    have hl : Fin.natAdd m (0 : Fin 1) = Fin.last m := by ext; simp
    have hc : ∀ i : Fin m, Fin.castAdd 1 i = i.castSucc := fun _ => rfl
    have hs : ∀ r, ∑ a : Fin m, A r a.castSucc + A r (Fin.last m) = 0 := fun r => by
      rw [← Fin.sum_univ_castSucc]; exact h r
    ext (i | i) (j | j)
    · simp [P, Q, ones, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks, red, M, e,
        Matrix.one_apply, hl, hc, sub_eq_add_neg]
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [P, Q, ones, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks, red, M, e,
        Matrix.one_apply, hl, hc]
      simp_rw [← sub_eq_add_neg, Finset.sum_sub_distrib]
      linarith [hs i.castSucc, hs (Fin.last m)]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [P, Q, ones, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks, red, M, e,
        Matrix.one_apply, hl, hc, toBlocks₂₁]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [P, Q, ones, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks, red, M, e,
        Matrix.one_apply, hl, hc]
      linarith [hs (Fin.last m)]
  rw [h1, h2, hB, charpoly_fromBlocks_zero₁₂, charpoly_zero]
  simp

/-- One factor `(X - v) ^ k` of the characteristic polynomial. -/
noncomputable def f (p : ℝ × ℕ) : ℝ[X] := (X - C p.1) ^ p.2

theorem charpoly_shift {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (P : List (ℝ × ℕ))
    (hs : (P.map Prod.snd).sum = m) (h : R.charpoly = (P.map f).prod) :
    (c • (1 : Matrix (Fin m) (Fin m) ℝ) - R).charpoly = (P.map fun p => f (c - p.1, p.2)).prod := by
  apply Polynomial.funext; intro t
  rw [eval_charpoly, eval_list_prod]
  have e1 : scalar (Fin m) t - (c • (1 : Matrix (Fin m) (Fin m) ℝ) - R)
      = -(scalar (Fin m) (c - t) - R) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  rw [e1, det_neg, ← eval_charpoly, h, eval_list_prod, Fintype.card_fin, ← hs]
  clear h hs
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add, f, eval_pow, eval_sub,
      eval_X, eval_C] at ih ⊢
    rw [← ih]
    have key : (t - (c - p.1)) ^ p.2 = (-1) ^ p.2 * (c - t - p.1) ^ p.2 := by
      rw [← mul_pow]; ring_nf
    rw [key]; ring

theorem lap_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    G.lapMatrix ℝ i j = if i = j then (G.degree i : ℝ) else if G.Adj i j then -1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hij, SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp

theorem lap_rowsum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    ∑ j, G.lapMatrix ℝ i j = 0 := by
  have := congrFun (G.lapMatrix_mulVec_const_eq_zero (R := ℝ)) i
  simpa [mulVec, dotProduct] using this

/-- Add an isolated vertex (the new last vertex). -/
def addIso {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin (n + 1)) :=
  G.map Fin.castSuccEmb

theorem addIso_adj_cs {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    (addIso G).Adj i.castSucc j.castSucc ↔ G.Adj i j := by
  rw [addIso, SimpleGraph.map_adj]
  constructor
  · rintro ⟨u, v, h, hu, hv⟩
    simp only [Fin.coe_castSuccEmb, Fin.castSucc_inj] at hu hv
    subst hu hv; exact h
  · intro h; exact ⟨i, j, h, rfl, rfl⟩

theorem addIso_not_adj_last {n : ℕ} (G : SimpleGraph (Fin n)) (j : Fin (n + 1)) :
    ¬ (addIso G).Adj (Fin.last n) j := by
  rw [addIso, SimpleGraph.map_adj]
  rintro ⟨u, v, -, hu, -⟩
  simp only [Fin.coe_castSuccEmb] at hu
  exact (Fin.castSucc_lt_last u).ne hu

theorem addIso_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel (addIso G).Adj] (i : Fin n) :
    ((addIso G).degree i.castSucc : ℝ) = G.degree i := by
  rw [SimpleGraph.degree_eq_sum_if_adj, SimpleGraph.degree_eq_sum_if_adj, Fin.sum_univ_castSucc]
  have : ¬ (addIso G).Adj i.castSucc (Fin.last n) := fun h => addIso_not_adj_last G _ h.symm
  simp [addIso_adj_cs, this]

theorem red_addIso {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel (addIso G).Adj] : red ((addIso G).lapMatrix ℝ) = G.lapMatrix ℝ := by
  ext i j
  simp only [red, of_apply, lap_apply, Fin.castSucc_inj, addIso_adj_cs, addIso_degree,
    (Fin.castSucc_lt_last j).ne', addIso_not_adj_last, if_false, sub_zero]

theorem lap_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y : Fin n) :
    Gᶜ.lapMatrix ℝ x y = (if x = y then (n : ℝ) else 0) - 1 - G.lapMatrix ℝ x y := by
  rw [lap_apply, lap_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [if_true]
    rw [SimpleGraph.degree_compl]
    have := G.degree_lt_card_verts x
    simp only [Fintype.card_fin] at this ⊢
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  · simp only [hxy, if_false, SimpleGraph.compl_adj, ne_eq, not_false_eq_true, true_and]
    by_cases hadj : G.Adj x y <;> simp [hadj]

theorem red_compl {m : ℕ} (G : SimpleGraph (Fin (m + 1))) [DecidableRel G.Adj] :
    red (Gᶜ.lapMatrix ℝ)
      = ((m + 1 : ℕ) : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - red (G.lapMatrix ℝ) := by
  ext i j
  simp only [red, of_apply, lap_compl, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.castSucc_inj, (Fin.castSucc_lt_last j).ne', if_false, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- The invariant: a graph on `Fin n` whose Laplacian has charpoly `X^b * ∏ (X - v)^k` over the
list `R`, with values positive and increasing, and every value `v` with `v + b - 1 ≤ n`. -/
def Good (n : ℕ) (c : List ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (b : ℕ) (R : List (ℝ × ℕ)),
    c = b :: R.map Prod.snd ∧ (∀ q ∈ R, 0 < q.1) ∧ R.Pairwise (fun p q => p.1 < q.1) ∧
    (∀ q ∈ R, q.1 + ((b : ℝ) - 1) ≤ n) ∧ (G.lapMatrix ℝ).charpoly = X ^ b * (R.map f).prod

theorem good_one : Good 1 [1] := by
  classical
  refine ⟨⊥, inferInstance, 1, [], rfl, by simp, by simp, by simp, ?_⟩
  rw [charpoly_red _ (lap_rowsum _), charpoly_isEmpty]
  simp

theorem good_iso {n b : ℕ} {z : List ℕ} (h : Good n (b :: z)) : Good (n + 1) ((b + 1) :: z) := by
  classical
  obtain ⟨G, _, b', R, hc, hpos, hpw, hinv, hch⟩ := h
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp hc
  refine ⟨addIso G, inferInstance, b + 1, R, rfl, hpos, hpw, ?_, ?_⟩
  · intro q hq; have := hinv q hq; push_cast; linarith
  · rw [charpoly_red _ (lap_rowsum _), red_addIso, hch]; ring

theorem good_compl {m y : ℕ} {z : List ℕ} (hy : 1 ≤ y) (hsum : y + 1 + z.sum = m + 1)
    (h : Good (m + 1) ((y + 1) :: z)) : Good (m + 1) (1 :: (y :: z).reverse) := by
  classical
  obtain ⟨G, _, b', R, hc, hpos, hpw, hinv, hch⟩ := h
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp hc
  have hred : (red (G.lapMatrix ℝ)).charpoly = ((((0 : ℝ), y) :: R).map f).prod := by
    have h1 := charpoly_red _ (lap_rowsum G)
    rw [hch] at h1
    have hX : (X : ℝ[X]) ≠ 0 := X_ne_zero
    apply mul_right_cancel₀ hX
    rw [← h1]; simp [f]; ring
  have hs : (((((0 : ℝ), y) :: R).map Prod.snd).sum) = m := by
    simp at hsum ⊢; omega
  have hsh := charpoly_shift _ ((m + 1 : ℕ) : ℝ) _ hs hred
  set R' : List (ℝ × ℕ) := ((((0 : ℝ), y) :: R).map fun p => (((m + 1 : ℕ) : ℝ) - p.1, p.2)).reverse
    with hR'
  have hmem : ∀ q ∈ R', q = (((m + 1 : ℕ) : ℝ), y) ∨ ∃ r ∈ R, q = (((m + 1 : ℕ) : ℝ) - r.1, r.2) := by
    intro q hq
    simp only [hR', List.mem_reverse, List.map_cons, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨r, hr, rfl⟩
    · left; simp
    · right; exact ⟨r, hr, rfl⟩
  refine ⟨Gᶜ, inferInstance, 1, R', ?_, ?_, ?_, ?_, ?_⟩
  · simp [hR', List.map_reverse]
  · intro q hq
    rcases hmem q hq with rfl | ⟨r, hr, rfl⟩
    · simp; positivity
    · have := hinv r hr; simp only; push_cast at this ⊢
      have : (1 : ℝ) ≤ y := by exact_mod_cast hy
      linarith
  · rw [hR', List.pairwise_reverse, List.pairwise_map, List.pairwise_cons]
    refine ⟨fun r hr => by simp; linarith [hpos r hr], hpw.imp fun hpq => by linarith⟩
  · intro q hq
    rcases hmem q hq with rfl | ⟨r, hr, rfl⟩
    · simp
    · have := hpos r hr; simp only; push_cast; linarith
  · rw [charpoly_red _ (lap_rowsum _), red_compl, hsh, hR', List.map_reverse, List.prod_reverse,
      List.map_map]
    simp only [pow_one]
    rw [mul_comm]; rfl

theorem build : ∀ (n : ℕ) (c : List ℕ), c ≠ [] → (∀ x ∈ c, 0 < x) → c.sum = n → Good n c := by
  intro n
  induction n with
  | zero =>
    intro c hc hpos hsum
    obtain ⟨x, d, rfl⟩ := List.exists_cons_of_ne_nil hc
    have := hpos x (by simp); simp at hsum; omega
  | succ m ih =>
    have hA : ∀ (b : ℕ) (z : List ℕ), 1 ≤ b → (∀ x ∈ z, 0 < x) → b + 1 + z.sum = m + 1 →
        Good (m + 1) ((b + 1) :: z) := by
      intro b z hb hz hs
      exact good_iso (ih (b :: z) (by simp) (by simp; exact ⟨by omega, hz⟩) (by simp; omega))
    intro c hc hpos hsum
    obtain ⟨x, d, rfl⟩ := List.exists_cons_of_ne_nil hc
    have hx := hpos x (by simp)
    have hd : ∀ y ∈ d, 0 < y := fun y hy => hpos y (by simp [hy])
    simp only [List.sum_cons] at hsum
    obtain ⟨b, rfl⟩ : ∃ b, x = b + 1 := ⟨x - 1, by omega⟩
    by_cases hb : 1 ≤ b
    · exact hA b d hb hd (by omega)
    · obtain rfl : b = 0 := by omega
      rcases hdr : d.reverse with _ | ⟨y, z⟩
      · have : d = [] := List.reverse_eq_nil_iff.mp hdr
        subst this
        obtain rfl : m = 0 := by simp at hsum; omega
        exact good_one
      · have hd' : d = (y :: z).reverse := by rw [← hdr, List.reverse_reverse]
        have hyz : ∀ w ∈ y :: z, 0 < w := fun w hw =>
          hd w (by rw [hd']; exact List.mem_reverse.mpr hw)
        have hy : 1 ≤ y := hyz y (by simp)
        have hs : y + 1 + z.sum = m + 1 := by
          rw [hd', List.sum_reverse] at hsum; simp at hsum; omega
        rw [hd']
        exact good_compl hy hs (hA y z hy (fun w hw => hyz w (by simp [hw])) hs)

theorem main_aux : ∀ (k : ℕ) (a : Fin k → ℕ), (∀ i, 0 < a i) →
    ∃ (G : SimpleGraph (Fin (∑ i, a i))) (_ : DecidableRel G.Adj) (ev : Fin k → ℝ),
      StrictAnti ev ∧ (G.lapMatrix ℝ).charpoly = ∏ i, (X - C (ev i)) ^ (a i) := by
  intro k a ha
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · classical
    have : IsEmpty (Fin (∑ i : Fin 0, a i)) := ⟨fun i => by have := i.2; simp at this⟩
    refine ⟨⊥, inferInstance, Fin.elim0, fun i => i.elim0, ?_⟩
    simp
  set c := (List.ofFn a).reverse with hcdef
  have hcne : c ≠ [] := by simp [hcdef]; omega
  have hcpos : ∀ x ∈ c, 0 < x := by
    intro x hx; simp [hcdef, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx; exact ha i
  have hcsum : c.sum = ∑ i, a i := by simp [hcdef, List.sum_ofFn]
  obtain ⟨G, inst, b, R, hc, hpos, hpw, -, hch⟩ := build _ c hcne hcpos hcsum
  set Q := ((((0 : ℝ), b) :: R)).reverse with hQ
  have hQs : Q.map Prod.snd = List.ofFn a := by
    rw [hQ, List.map_reverse, List.map_cons, ← hc, hcdef, List.reverse_reverse]
  have hlen : Q.length = k := by
    have := congrArg List.length hQs; simpa using this
  have hQpw : Q.Pairwise (fun p q => q.1 < p.1) := by
    rw [hQ, List.pairwise_reverse, List.pairwise_cons]
    exact ⟨fun r hr => hpos r hr, hpw⟩
  have hsnd : ∀ (i : ℕ) (hi : i < Q.length), (Q[i]).2 = a ⟨i, by omega⟩ := by
    intro i hi
    have := List.getElem_of_eq hQs (i := i) (by simpa using hi)
    simpa using this
  refine ⟨G, inst, fun i => (Q[i.1]'(by omega)).1, ?_, ?_⟩
  · intro i j hij
    exact List.pairwise_iff_getElem.mp hQpw i.1 j.1 (by omega) (by omega) hij
  · rw [hch]
    have e1 : X ^ b * (R.map f).prod = (Q.map f).prod := by
      rw [hQ, List.map_reverse, List.prod_reverse]; simp [f]
    rw [e1, ← List.prod_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_ofFn, f]
      rw [hsnd i (by simpa using h1)]

end OMA.P370748

theorem OMA.solution : type_of% @OMA.S_mo_370748.main := OMA.P370748.main_aux
