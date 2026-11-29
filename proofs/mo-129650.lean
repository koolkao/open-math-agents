import OMAStatements.S_mo_129650
import Mathlib

/-!
MathOverflow 129650. Bounds: with centered samples `u₁, u₂, u₃` and `p = ∑ u₁²`, apply
Cauchy–Schwarz to `p u₂ - s₁₂ u₁` and `p u₃ - s₁₃ u₁`, which gives
`(c - ab)² ≤ (1 - a²)(1 - b²)`. Realization for `n ≥ 4`: combinations of the three orthogonal
zero-sum vectors `(1,-1,1,-1,0,…)`, `(1,1,-1,-1,0,…)`, `(1,-1,-1,1,0,…)`.
-/

namespace OMA.P129650

open OMA.S_mo_129650 Finset

theorem sdev_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sdev x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem sdev_pos {n : ℕ} {x : Fin n → ℝ} (h : Nonconst x) : 0 < sdev x x := by
  rcases (sdev_self_nonneg x).lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    obtain ⟨i, j, hij⟩ := h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (x i - mean x))).1
      h1.symm
    have hi := hz i (mem_univ _)
    have hj := hz j (mem_univ _)
    have hi' : x i - mean x = 0 := mul_self_eq_zero.1 hi
    have hj' : x j - mean x = 0 := mul_self_eq_zero.1 hj
    exact hij (by linarith)

theorem nonconst_of_sdev {n : ℕ} {x : Fin n → ℝ} (h : sdev x x ≠ 0) : Nonconst x := by
  by_contra hc
  apply h
  simp only [Nonconst, not_exists, not_not] at hc
  unfold sdev
  apply Finset.sum_eq_zero
  intro i _
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := Fin.pos i
    exact_mod_cast this.ne'
  have hm : mean x = x i := by
    unfold mean
    rw [Finset.sum_congr rfl (fun j _ => hc j i)]
    simp
    field_simp
  rw [hm]; ring

theorem bound {n : ℕ} (x₁ x₂ x₃ : Fin n → ℝ) (h₁ : Nonconst x₁) (h₂ : Nonconst x₂)
    (h₃ : Nonconst x₃) :
    (cor x₂ x₃ - cor x₁ x₂ * cor x₁ x₃) ^ 2 ≤
      (1 - cor x₁ x₂ ^ 2) * (1 - cor x₁ x₃ ^ 2) := by
  have hp := sdev_pos h₁
  have hq := sdev_pos h₂
  have hr := sdev_pos h₃
  set u₁ : Fin n → ℝ := fun i => x₁ i - mean x₁ with hu₁
  set u₂ : Fin n → ℝ := fun i => x₂ i - mean x₂ with hu₂
  set u₃ : Fin n → ℝ := fun i => x₃ i - mean x₃ with hu₃
  have e : ∀ x y : Fin n → ℝ, sdev x y = ∑ i, (x i - mean x) * (y i - mean y) := fun _ _ => rfl
  set p := sdev x₁ x₁ with hpdef
  set q := sdev x₂ x₂ with hqdef
  set r := sdev x₃ x₃ with hrdef
  set s₁₂ := sdev x₁ x₂ with h12
  set s₁₃ := sdev x₁ x₃ with h13
  set s₂₃ := sdev x₂ x₃ with h23
  have s₂₁ : sdev x₂ x₁ = s₁₂ := by
    rw [h12, e, e]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have s₃₁ : sdev x₃ x₁ = s₁₃ := by
    rw [h13, e, e]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- the key Cauchy–Schwarz
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => p * u₂ i - s₁₂ * u₁ i)
    (fun i => p * u₃ i - s₁₃ * u₁ i)
  have expand : ∀ (α β γ δ : ℝ) (f g h k : Fin n → ℝ),
      ∑ i, (α * f i - β * g i) * (γ * h i - δ * k i) =
        α * γ * ∑ i, f i * h i - α * δ * ∑ i, f i * k i - β * γ * ∑ i, g i * h i
          + β * δ * ∑ i, g i * k i := by
    intro α β γ δ f g h k
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have sq2 : ∀ (α β : ℝ) (f g : Fin n → ℝ), ∑ i, (α * f i - β * g i) ^ 2 =
      ∑ i, (α * f i - β * g i) * (α * f i - β * g i) :=
    fun α β f g => Finset.sum_congr rfl fun i _ => sq _
  rw [sq2, sq2, expand, expand, expand] at cs
  have E : ∀ x y : Fin n → ℝ, ∑ i, (x i - mean x) * (y i - mean y) = sdev x y := fun _ _ => rfl
  simp only [hu₁, hu₂, hu₃, E, s₂₁, s₃₁] at cs
  rw [← hpdef, ← hqdef, ← hrdef, ← h12, ← h13, ← h23] at cs
  have cs' : (p * s₂₃ - s₁₂ * s₁₃) ^ 2 ≤ (p * q - s₁₂ ^ 2) * (p * r - s₁₃ ^ 2) := by
    have : p ^ 2 * (p * s₂₃ - s₁₂ * s₁₃) ^ 2 ≤ p ^ 2 * ((p * q - s₁₂ ^ 2) * (p * r - s₁₃ ^ 2)) := by
      nlinarith [cs]
    exact le_of_mul_le_mul_left this (by positivity)
  -- rewrite the correlations
  obtain ⟨P, hP, hPp⟩ : ∃ P, 0 < P ∧ p = P ^ 2 := ⟨Real.sqrt p, Real.sqrt_pos.2 hp,
    (Real.sq_sqrt hp.le).symm⟩
  obtain ⟨Q, hQ, hQq⟩ : ∃ Q, 0 < Q ∧ q = Q ^ 2 := ⟨Real.sqrt q, Real.sqrt_pos.2 hq,
    (Real.sq_sqrt hq.le).symm⟩
  obtain ⟨S, hS, hSr⟩ : ∃ S, 0 < S ∧ r = S ^ 2 := ⟨Real.sqrt r, Real.sqrt_pos.2 hr,
    (Real.sq_sqrt hr.le).symm⟩
  have c12 : cor x₁ x₂ = s₁₂ / (P * Q) := by
    unfold cor; rw [← hpdef, ← hqdef, ← h12, hPp, hQq, ← mul_pow, Real.sqrt_sq (by positivity)]
  have c13 : cor x₁ x₃ = s₁₃ / (P * S) := by
    unfold cor; rw [← hpdef, ← hrdef, ← h13, hPp, hSr, ← mul_pow, Real.sqrt_sq (by positivity)]
  have c23 : cor x₂ x₃ = s₂₃ / (Q * S) := by
    unfold cor; rw [← hqdef, ← hrdef, ← h23, hQq, hSr, ← mul_pow, Real.sqrt_sq (by positivity)]
  rw [c12, c13, c23]
  rw [hPp, hQq, hSr] at cs'
  have key : (s₂₃ / (Q * S) - s₁₂ / (P * Q) * (s₁₃ / (P * S))) ^ 2 =
      (P ^ 2 * s₂₃ - s₁₂ * s₁₃) ^ 2 / (P ^ 4 * Q ^ 2 * S ^ 2) := by
    field_simp
  have key2 : (1 - (s₁₂ / (P * Q)) ^ 2) * (1 - (s₁₃ / (P * S)) ^ 2) =
      (P ^ 2 * Q ^ 2 - s₁₂ ^ 2) * (P ^ 2 * S ^ 2 - s₁₃ ^ 2) / (P ^ 4 * Q ^ 2 * S ^ 2) := by
    field_simp
  rw [key, key2]
  exact div_le_div_of_nonneg_right cs' (by positivity)

theorem part1 (n : ℕ) (a b : ℝ) : R n a b ⊆
    Set.Icc (a * b - Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)))
      (a * b + Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2))) := by
  rintro c ⟨x₁, x₂, x₃, h₁, h₂, h₃, ha, hb, hc⟩
  have h := bound x₁ x₂ x₃ h₁ h₂ h₃
  rw [ha, hb, hc] at h
  have := abs_le.1 (Real.abs_le_sqrt h)
  constructor <;> linarith [this.1, this.2]


/-- Values of the sample vectors, supported on the first four coordinates. -/
def G (α β γ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then α + β + γ else if k = 1 then -α + β - γ else if k = 2 then α - β - γ
  else if k = 3 then -α - β + γ else 0

def vec (n : ℕ) (α β γ : ℝ) : Fin n → ℝ := fun i => G α β γ i.val

theorem sum4 {n : ℕ} (hn : 4 ≤ n) (F : ℕ → ℝ) (hF : ∀ k, 4 ≤ k → F k = 0) :
    ∑ i : Fin n, F i = F 0 + F 1 + F 2 + F 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Fin.sum_univ_eq_sum_range (fun k => F k) (4 + m), Finset.sum_range_add]
  have : ∑ x ∈ range m, F (4 + x) = 0 :=
    Finset.sum_eq_zero fun k _ => hF _ (by omega)
  rw [this]
  simp [Finset.sum_range_succ]

theorem G_zero (α β γ : ℝ) (k : ℕ) (hk : 4 ≤ k) : G α β γ k = 0 := by
  unfold G
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem mean_vec {n : ℕ} (hn : 4 ≤ n) (α β γ : ℝ) : mean (vec n α β γ) = 0 := by
  unfold mean vec
  rw [sum4 hn (G α β γ) (G_zero α β γ)]
  have : G α β γ 0 + G α β γ 1 + G α β γ 2 + G α β γ 3 = 0 := by simp [G]; ring
  rw [this, zero_div]

theorem sdev_vec {n : ℕ} (hn : 4 ≤ n) (α β γ α' β' γ' : ℝ) :
    sdev (vec n α β γ) (vec n α' β' γ') = 4 * (α * α' + β * β' + γ * γ') := by
  unfold sdev
  rw [mean_vec hn, mean_vec hn]
  simp only [sub_zero]
  show ∑ i : Fin n, G α β γ i.val * G α' β' γ' i.val = _
  rw [sum4 hn (fun k => G α β γ k * G α' β' γ' k)
    (fun k hk => by simp [G_zero α β γ k hk])]
  simp [G]
  ring

theorem cor_vec {n : ℕ} (hn : 4 ≤ n) (α β γ α' β' γ' : ℝ) (h : α ^ 2 + β ^ 2 + γ ^ 2 = 1)
    (h' : α' ^ 2 + β' ^ 2 + γ' ^ 2 = 1) :
    cor (vec n α β γ) (vec n α' β' γ') = α * α' + β * β' + γ * γ' := by
  unfold cor
  rw [sdev_vec hn, sdev_vec hn, sdev_vec hn]
  have : 4 * (α * α + β * β + γ * γ) * (4 * (α' * α' + β' * β' + γ' * γ')) = 4 ^ 2 := by
    nlinarith [h, h']
  rw [this, Real.sqrt_sq (by norm_num)]
  ring

theorem nonconst_vec {n : ℕ} (hn : 4 ≤ n) (α β γ : ℝ) (h : α ^ 2 + β ^ 2 + γ ^ 2 = 1) :
    Nonconst (vec n α β γ) := by
  apply nonconst_of_sdev
  rw [sdev_vec hn]
  nlinarith [h]

theorem part2 (n : ℕ) (hn : 4 ≤ n) (a : ℝ) (ha : a ∈ Set.Icc (-1 : ℝ) 1) (b : ℝ)
    (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    R n a b = Set.Icc (a * b - Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)))
      (a * b + Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2))) := by
  apply le_antisymm (part1 n a b)
  rintro c ⟨hc1, hc2⟩
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have hA : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hB : 0 ≤ 1 - b ^ 2 := by nlinarith
  set A := Real.sqrt (1 - a ^ 2) with hAdef
  set B := Real.sqrt (1 - b ^ 2) with hBdef
  have hA2 : A ^ 2 = 1 - a ^ 2 := Real.sq_sqrt hA
  have hB2 : B ^ 2 = 1 - b ^ 2 := Real.sq_sqrt hB
  have hD : Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) = A * B := Real.sqrt_mul hA _
  rw [hD] at hc1 hc2
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  obtain ⟨t, ht1, ht2, htc⟩ : ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ c = a * b + A * B * t := by
    rcases (mul_nonneg hA0 hB0).lt_or_eq with hpos | hzero
    · refine ⟨(c - a * b) / (A * B), ?_, ?_, ?_⟩
      · rw [le_div_iff₀ hpos]; linarith
      · rw [div_le_iff₀ hpos]; linarith
      · rw [mul_div_cancel₀ _ hpos.ne']; ring
    · refine ⟨0, by norm_num, by norm_num, ?_⟩
      rw [← hzero] at hc1 hc2; linarith
  have hT : 0 ≤ 1 - t ^ 2 := by nlinarith
  set T := Real.sqrt (1 - t ^ 2) with hTdef
  have hT2 : T ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hT
  have n1 : (1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1 := by norm_num
  have n2 : a ^ 2 + A ^ 2 + 0 ^ 2 = 1 := by rw [hA2]; ring
  have n3 : b ^ 2 + (B * t) ^ 2 + (B * T) ^ 2 = 1 := by
    have : (B * t) ^ 2 + (B * T) ^ 2 = B ^ 2 * (t ^ 2 + T ^ 2) := by ring
    rw [add_assoc, this, hT2, hB2]; ring
  refine ⟨vec n 1 0 0, vec n a A 0, vec n b (B * t) (B * T), nonconst_vec hn _ _ _ n1,
    nonconst_vec hn _ _ _ n2, nonconst_vec hn _ _ _ n3, ?_, ?_, ?_⟩
  · rw [cor_vec hn _ _ _ _ _ _ n1 n2]; ring
  · rw [cor_vec hn _ _ _ _ _ _ n1 n3]; ring
  · rw [cor_vec hn _ _ _ _ _ _ n2 n3, htc]; ring

end OMA.P129650

theorem OMA.solution : type_of% @OMA.S_mo_129650.main :=
  ⟨OMA.P129650.part1, OMA.P129650.part2⟩

