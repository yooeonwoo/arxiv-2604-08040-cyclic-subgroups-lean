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

/-- **Theorem 3.1.** Below `5 * 2^(t - 2)` cyclic subgroups, the group is nilpotent. -/
theorem nilpotent_of_cyc_lt (h : cyc G < 5 * 2 ^ (numPrimeFactors G - 2)) :
    Group.IsNilpotent G := by
  sorry

/-- **Theorem 4.2.** Below `2^(t + 1)` cyclic subgroups, the group is solvable. -/
theorem solvable_of_cyc_lt_two_pow_succ (h : cyc G < 2 ^ (numPrimeFactors G + 1)) :
    Group.IsSolvable G := by
  sorry

end Arxiv.«2604.08040»
