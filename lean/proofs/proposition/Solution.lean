import Target

open Polynomial

-- Only the lag-eight entry is nonzero. Its multiplier depends on the phase.
private def ConditionalRecurrence.table (i : Fin 4) (j : Fin 8) : ℝ :=
  if j = 7 then (i.val : ℝ) + 1 else 0

private def ConditionalRecurrence.base (i : Fin 4) : ℝ := (i.val : ℝ) + 1

private def ConditionalRecurrence.sequence (i : Fin 4) (n : ℕ) : ℝ :=
  if n % 8 = i.val then base i ^ (n / 8) else 0

private theorem ConditionalRecurrence.is_sequence (i : Fin 4) (n : ℕ) (hn : 8 ≤ n) :
    sequence i n = ∑ j : Fin 8,
      table ⟨n % 4, Nat.mod_lt _ (by decide)⟩ j * sequence i (n - (j.val + 1)) := by
  rw [Finset.sum_eq_single (7 : Fin 8)]
  · have hmod : (n - 8) % 8 = n % 8 := by omega
    have hdiv : (n - 8) / 8 + 1 = n / 8 := by omega
    change sequence i n = base ⟨n % 4, _⟩ * sequence i (n - 8)
    unfold sequence
    rw [hmod]
    split_ifs with hi
    · have hi' : n % 4 = i.val := by omega
      have hphase : (⟨n % 4, Nat.mod_lt n (by decide)⟩ : Fin 4) = i := Fin.ext hi'
      rw [hphase, ← hdiv, pow_succ, mul_comm]
    · simp
  · intro j _ hj
    simp [table, hj]
  · simp

private theorem ConditionalRecurrence.sequence_at (i : Fin 4) {r : ℕ} (hr : r < 8) (j : ℕ) :
    sequence i (8 - r + i.val + j) =
      if j % 8 = r then base i ^ (j / 8) * base i else 0 := by
  have hi := i.isLt
  have hmod : (8 - r + i.val + j) % 8 = i.val ↔ j % 8 = r := by omega
  unfold sequence
  simp only [hmod]
  split_ifs with he
  · have hdiv : (8 - r + i.val + j) / 8 = j / 8 + 1 := by omega
    rw [hdiv, pow_succ]
  · rfl

-- On a sequence supported on one residue class, only exponents in that class contribute.
private noncomputable def ConditionalRecurrence.polynomial {d : ℕ} (b : Fin d → ℝ) :
    Polynomial ℝ :=
  X ^ (d / 8) -
    ∑ j : Fin d, if j.val % 8 = d % 8 then C (b j) * X ^ (j.val / 8) else 0

private theorem ConditionalRecurrence.leading_coeff {d : ℕ} (b : Fin d → ℝ) :
    (polynomial b).coeff (d / 8) = 1 := by
  unfold polynomial
  rw [coeff_sub, coeff_X_pow, ite_eq_left rfl, finsetSum_coeff]
  rw [Finset.sum_eq_zero, sub_zero]
  intro j _
  split_ifs with hj
  · have hj' : j.val / 8 < d / 8 := by have := j.isLt; omega
    simp [coeff_C_mul, coeff_X_pow, Ne.symm hj'.ne]
  · simp

private theorem ConditionalRecurrence.degree_bound {d : ℕ} (b : Fin d → ℝ) :
    (polynomial b).natDegree ≤ d / 8 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  unfold polynomial
  rw [coeff_sub, coeff_X_pow, ite_eq_right (by omega), finsetSum_coeff]
  rw [Finset.sum_eq_zero, sub_zero]
  intro j _
  split_ifs with hj
  · have hj' : j.val / 8 < n := by have := j.isLt; omega
    simp [coeff_C_mul, coeff_X_pow, Ne.symm hj'.ne]
  · simp

private theorem ConditionalRecurrence.root_of_recurrence {d : ℕ} (b : Fin d → ℝ)
    (i : Fin 4) (hs : ∀ n, sequence i (n + d) = ∑ j : Fin d, b j * sequence i (n + j.val)) :
    (polynomial b).IsRoot (base i) := by
  have hr : d % 8 < 8 := Nat.mod_lt _ (by decide)
  specialize hs (8 - d % 8 + i.val)
  simp only [sequence_at i hr, ite_true] at hs
  have hm (j : Fin d) :
      b j * (if j.val % 8 = d % 8 then base i ^ (j.val / 8) * base i else 0) =
        (if j.val % 8 = d % 8 then b j * base i ^ (j.val / 8) else 0) * base i := by
    split <;> simp [mul_assoc, *]
  simp only [hm, ← Finset.sum_mul] at hs
  have hb : base i ≠ 0 := by unfold base; positivity
  have he := mul_right_cancel₀ hb hs
  unfold IsRoot polynomial
  rw [eval_sub, eval_X_pow, eval_finsetSum, sub_eq_zero]
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

private theorem ConditionalRecurrence.four_roots {p : Polynomial ℝ} (hp : p ≠ 0)
    (h : ∀ i : Fin 4, p.IsRoot (base i)) : 4 ≤ p.natDegree := by
  classical
  have hinj : Function.Injective base := by
    intro i j hij
    apply Fin.ext
    unfold base at hij
    exact_mod_cast add_right_cancel hij
  have hsub : Finset.univ.image base ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (h i))
  calc
    4 = (Finset.univ.image base).card := by rw [Finset.card_image_of_injective _ hinj]; decide
    _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨d, _, hd, b, hb⟩ :=
    h 4 8 (by decide) (by decide) (Or.inr (by decide)) ConditionalRecurrence.table
  have hd' : d < 32 := by simpa using hd
  have hp : ConditionalRecurrence.polynomial b ≠ 0 := by
    intro hz
    have hl := ConditionalRecurrence.leading_coeff b
    rw [hz, coeff_zero] at hl
    norm_num at hl
  have hroots := ConditionalRecurrence.four_roots hp fun i =>
    ConditionalRecurrence.root_of_recurrence b i (hb _ (ConditionalRecurrence.is_sequence i))
  have hbound := ConditionalRecurrence.degree_bound b
  omega
