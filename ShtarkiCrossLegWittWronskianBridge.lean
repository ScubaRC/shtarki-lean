import ShtarkiAbcUpperWaistAndWitt

/-! Bridge 21. The integer formula transports coefficients separately from
the exchange of the two middle coordinates. -/
set_option autoImplicit false
noncomputable section
namespace MarkXI.Cross
open MvPolynomial ShtarkiAbcUpperWaistAndWitt

abbrev Four (R : Type) [CommRing R] := MvPolynomial (Fin 4) R
abbrev Slots := WittCoordVar Unit (fun _ => 4)

/-- (1,p,q,pq) to (1,q,p,pq). -/
def slots (i : Fin 4) : Slots := ⟨(), Equiv.swap (1 : Fin 4) 2 i⟩

theorem slots_injective : Function.Injective slots := by
  intro i j h
  exact (Equiv.swap (1 : Fin 4) 2).injective (congrArg (fun v : Slots => v.2) h)

theorem slots_bijective : Function.Bijective slots := by
  refine ⟨slots_injective, ?_⟩
  rintro ⟨u,j⟩
  cases u
  exact ⟨Equiv.swap (1 : Fin 4) 2 j, by simp [slots]⟩

variable {R S : Type} [CommRing R] [CommRing S]

def E (q : ℕ) (f : Four R) : Four R :=
  pderiv (1 : Fin 4) f - X (1 : Fin 4) ^ (q-1) * pderiv (3 : Fin 4) f

theorem coefficient_change (φ : R →+* S) (q : ℕ) (f : Four R) :
    MvPolynomial.map φ (E q f) = E q (MvPolynomial.map φ f) := by
  rw [E,E,map_sub,map_mul,map_pow,map_X,pderiv_map,pderiv_map]

def adjacent (q : ℕ) (f : MvPolynomial Slots R) :=
  wittSubTopDeriv q (slots 3) (by decide) f

theorem transport (q : ℕ) (f : Four R) :
    rename slots (E q f) = adjacent q (rename slots f) := by
  have e : wittSubTopCoord (slots 3) (by decide) = slots 1 := by decide
  rw [adjacent, wittSubTopDeriv_apply, e, pderiv_rename slots_injective,
    pderiv_rename slots_injective, E, map_sub, map_mul, map_pow, rename_X]

theorem iterate_transport (q n : ℕ) (f : Four R) :
    rename slots ((E q)^[n] f) = (adjacent q)^[n] (rename slots f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',transport,ih]

theorem restricted (q : ℕ) [Fact q.Prime] (f : Four (ZMod q)) :
    (E q)^[q] f = pderiv (3 : Fin 4) f := by
  apply rename_injective slots slots_injective
  rw [iterate_transport, ← pderiv_rename slots_injective]
  exact wittSubTopDeriv_iterate_prime (slots 3) (by decide) _

/-- An upstream residual can be supplied by its action on the four variables
    once it is a derivation over the base ring. -/
theorem of_derivation (q : ℕ) (D : Derivation R (Four R) (Four R))
    (h : ∀ i : Fin 4, D (X i) = E q (X i)) (f : Four R) :
    D f = E q f := by
  let T : Derivation R (Four R) (Four R) :=
    pderiv (1 : Fin 4) - (X (1 : Fin 4) ^ (q-1) : Four R) • pderiv (3 : Fin 4)
  have he (g : Four R) : T g = E q g := by simp [T, E]
  have hd : D = T := by
    ext i : 1
    exact (h i).trans (he _).symm
  rw [hd, he]

end MarkXI.Cross
end
