module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace Arxiv.«2604.08040»

variable (G : Type*) [Group G] [Fintype G]

/-- The number of cyclic subgroups of a finite group `G`. -/
noncomputable def cyc : ℕ :=
  Nat.card {H : Subgroup G // IsCyclic H}

/-- The number of distinct prime divisors of the order of `G`. -/
noncomputable def numPrimeFactors : ℕ :=
  (Fintype.card G).primeFactors.card

end Arxiv.«2604.08040»
