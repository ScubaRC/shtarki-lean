import ShtarkiTwoLegMaster

/-! An external client. Supply the upstream square coordinates and a derivation
on Fin 4. Both criteria give measurements on the caller's own normalized steps. -/

set_option autoImplicit false
noncomputable section
namespace ShtarkiTwoLegMaster.Bridge
open MarkXI MvPolynomial

theorem use_supplied_data
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {a b : O}
    (hne : p ≠ q) (ha : Orientation.Generator p a) (hb : Orientation.Generator q b)
    {c : Witt.Square O} {z : Witt.Square Whole} {A P : Whole}
    (hc : Witt.Constant p q a c)
    (hm : Witt.GhostProduct p q (C ∘ c) universalInput z)
    (hf : Witt.GhostFrob p q z A P)
    (D : Derivation (ZMod q) (Cross.Four (ZMod q)) (Cross.Four (ZMod q)))
    (hD : ∀ i : Fin 4, D (X i) = Cross.E q (X i))
    (U : Bundle.Pair p q) :
    (∀ (t : ZMod q) (ht : t^2 = -1),
      (p : ZMod q)⁻¹ * eval (unitInput q) (rename Cross.slots
        ((D : Cross.Four (ZMod q) → Cross.Four (ZMod q))^[q] (reduceAt ht P))) = ev a t ∧
      carryScore P t = ev (c 2) t) ∧
    ((p : ZMod q)^((q-1)/2) = -1 →
      ∃ b' : O, (b' = b ∨ b' = mirror b) ∧ ∃ r : ℤ,
        Resolved p q a b' (a^((q-1)/2)-1) r (characterScore p q P) ∧
        Measurement U a b' (a^((q-1)/2)-1) r) ∧
    (∀ g : O, Represents q (c 2) g → (a.im : ZMod q) = 0 →
      (normSq g : ZMod q) = 0 → ¬ (q : O) ∣ g →
      ∃ b' : O, (b' = b ∨ b' = mirror b) ∧ ∃ r : ℤ,
        Resolved p q a b' g r (carryScore P) ∧ Measurement U a b' g r) := by
  have hP := from_product hne ha hb hc hm hf
  refine ⟨fun t ht => ⟨from_derivation hP D hD t ht,(hP.scores t ht).2⟩,?_,?_⟩
  · intro hχ
    obtain ⟨b',h,r,hw⟩ := quadratic_bridge hne ha hb hP hχ
    exact ⟨b',h,r,hw.selection,hw.measurements U⟩
  · intro g hg tie hd hn
    obtain ⟨_,b',h,r,hw⟩ := carry_bridge hne ha hb hP hg tie hd hn
    exact ⟨b',h,r,hw.selection,hw.measurements U⟩

end ShtarkiTwoLegMaster.Bridge
end
