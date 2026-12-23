import ShtarkiCompletedGeometry

/-! External comparison with the conventional cardinal-based rank.
This check is not a dependency of the construction or the two-leg theorems. -/

open ShtarkiCompletedGeometry

theorem finite_stage_rank_agrees {K α : Type*} [Field K] [Fintype α]
    (U : Submodule K (α → K)) :
    basisCount K ↥U = Module.finrank K ↥U := by
  obtain ⟨_, ⟨b⟩⟩ := exists_fin_basis_pi U
  rw [basisCount_of_basis b, Module.finrank_eq_card_basis b]
