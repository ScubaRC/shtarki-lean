import ShtarkiCompletedGeometry

/-! Bridge 22. The input is a normalized pair of ranks on the existing completed
rational geometry. Both orderings of the primes have a concrete witness. -/
set_option autoImplicit false
noncomputable section
namespace MarkXI.Bundle
open ShtarkiCompletedGeometry

abbrev Rank := Set.Icc (0 : ℝ) 1

structure Pair (p q : ℕ) where
  left : Rank
  right : Rank
  left_pos : 0 < left.val
  right_pos : 0 < right.val
  scale : max left.val right.val = 1
  balance : left.val * Real.log p = right.val * Real.log q

variable {p q : ℕ}

local instance residueFields :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], Field (PrimeResidueZMod ℓ) := fun _ _ => inferInstance
local instance residueChars :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], CharP (PrimeResidueZMod ℓ) ℓ := fun ℓ _ => ZMod.charP ℓ

def Pair.steps (b : Pair p q) :=
  let G := canonicalCompletedShtarkiGeometryZMod
  G.M.directSum (G.step_Q b.left) (G.step_Q b.right)

def Pair.swap (b : Pair p q) : Pair q p :=
  ⟨b.right,b.left,b.right_pos,b.left_pos,(max_comm _ _).trans b.scale,b.balance.symm⟩

theorem Pair.left_degree (b : Pair p q) (hp : 0 < Real.log p) (hq : 0 < Real.log q) :
    b.left.val * Real.log p = min (Real.log p) (Real.log q) := by
  apply le_antisymm
  · exact le_min (mul_le_of_le_one_left hp.le b.left.property.2)
      (b.balance.le.trans (mul_le_of_le_one_left hq.le b.right.property.2))
  · rcases max_choice b.left.val b.right.val with e | e
    · rw [← e,b.scale,one_mul]
      exact min_le_left _ _
    · rw [b.balance,← e,b.scale,one_mul]
      exact min_le_right _ _

private theorem pos (p : ℕ) [Fact p.Prime] : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

variable [Fact p.Prime] [Fact q.Prime]

def descending (h : q ≤ p) : Pair p q :=
  let hu := div_pos (pos q) (pos p)
  let he := (div_le_one (pos p)).mpr
    (Real.log_le_log (Nat.cast_pos.mpr (Fact.out : q.Prime).pos) (Nat.cast_le.mpr h))
  ⟨⟨Real.log q / Real.log p, hu.le, he⟩, ⟨1,zero_le_one,le_rfl⟩,
    hu, one_pos, max_eq_right he, (div_mul_cancel₀ _ (pos p).ne').trans (one_mul _).symm⟩

def ordered (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Pair p q :=
  if h : q ≤ p then descending h else (descending (le_of_not_ge h)).swap

theorem left_of_descending (h : q ≤ p) :
    (ordered p q).left.val = Real.log q / Real.log p ∧ (ordered p q).right.val = 1 := by
  rw [ordered,dite_eq_left h]
  exact ⟨rfl,rfl⟩

theorem left_of_ascending (h : p < q) :
    (ordered p q).left.val = 1 ∧ (ordered p q).right.val = Real.log p / Real.log q := by
  rw [ordered,dite_eq_right (not_le.mpr h)]
  exact ⟨rfl,rfl⟩

end MarkXI.Bundle
end
