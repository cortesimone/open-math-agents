import OMAStatements.S_mo_266008

theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y hS hY
  have factor : ∀ p ∈ S, (1 - f p / p)⁻¹ ≤ (1 - f p)⁻¹ := by
    intro p hp
    rcases hS p hp with ⟨hp, hf0, hf1⟩
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (1 : ℝ) ≤ p := by linarith
    have hdiv : f p / p ≤ f p := by
      rw [div_le_iff₀ hp0]
      simpa using (mul_le_mul_of_nonneg_left hp1 hf0)
    have hbase : 0 < 1 - f p := by linarith
    have hwide : 0 < 1 - f p / p := by linarith
    exact (inv_le_inv₀ hwide hbase).mpr (by linarith)
  have hnonneg : ∀ p ∈ S, 0 ≤ (1 - f p / p)⁻¹ := by
    intro p hp
    rcases hS p hp with ⟨hp, hf0, hf1⟩
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (1 : ℝ) ≤ p := by linarith
    have hdiv : f p / p ≤ f p := by
      rw [div_le_iff₀ hp0]
      simpa using (mul_le_mul_of_nonneg_left hp1 hf0)
    have hwide : 0 < 1 - f p / p := by linarith
    exact inv_nonneg.mpr hwide.le
  exact le_trans (Finset.prod_le_prod hnonneg factor) hY
