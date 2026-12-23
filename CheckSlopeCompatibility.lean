import ShtarkiTwoLegContinuousBundle

/-! Compare the explicit image bases in Module 22 with the public TV6b
    rank-drop statistic. The cardinal-based comparison stays external. -/

open ShtarkiMultiCoinTowerVerdict ShtarkiTwoLegContinuousBundle

theorem slope_basis_agrees {p r : ℕ} [Fact p.Prime] {a b : ℤ}
    (hr : 0 < r) (hp : (p : ℤ) ∣ a+b) :
    modPrimeRankDropGen p (slope r a b) = 1/2 := by
  obtain ⟨B⟩ := slope_basis r hp
  have he : Matrix.rank ((slope r a b).map (Int.castRingHom (ZMod p))) = r := by
    have h := Module.finrank_eq_card_basis B
    rw [Fintype.card_fin] at h
    exact h
  rw [modPrimeRankDropGen,he]
  simp only [Index,Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  field_simp
  ring
