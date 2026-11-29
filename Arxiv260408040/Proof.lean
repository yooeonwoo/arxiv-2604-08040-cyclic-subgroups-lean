module

public import Arxiv260408040.Defs
import Mathlib

/-!
# Group Structure via Cyclic Subgroup Counts (Das–Dey–Sharma 2026)

This file proves two structural theorems from `FormalConjectures.Arxiv.«2604.08040».Conjecture5_5`:
- `nilpotent_of_cyc_lt` (Theorem 3.1): `cyc G < 5 * 2 ^ (numPrimeFactors G - 2) → Group.IsNilpotent G`
- `solvable_of_cyc_lt_two_pow_succ` (Theorem 4.2): `cyc G < 2 ^ (numPrimeFactors G + 1) → Group.IsSolvable G`
-/

open scoped BigOperators
open Finset Subgroup

namespace Arxiv2604Proof

/-- Shorthand for the normalizer of a subgroup `H ≤ G`. -/
abbrev sNorm {G : Type*} [Group G] (H : Subgroup G) : Subgroup G :=
  Subgroup.normalizer (H : Set G)

/- ### Part 1: Pure natural-number arithmetic and finite-group helpers -/

lemma pow_natCard_eq_one {G : Type*} [Group G] [Finite G] (g : G) :
    g ^ Nat.card G = 1 := by
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact pow_card_eq_one

lemma exists_prime_orderOf_dvd_natCard {G : Type*} [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] (hdvd : p ∣ Nat.card G) :
    ∃ g : G, orderOf g = p := by
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hdvd
  exact exists_prime_orderOf_dvd_card p hdvd

lemma prod_primes_dvd_of_forall_dvd {s : Finset ℕ} {n : ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ n) : (∏ p ∈ s, p) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha := hs a (Finset.mem_insert_self a t)
    have ht : (∏ p ∈ t, p) ∣ n := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp' := (hs p (Finset.mem_insert_of_mem hp)).1
      exact (ha.1.coprime_iff_not_dvd).mpr fun hdvd =>
        hat (((Nat.prime_dvd_prime_iff_eq ha.1 hp').mp hdvd) ▸ hp)
    exact hcop.mul_dvd_of_dvd_of_dvd ha.2 ht

lemma pow_le_prod_of_forall_le {s : Finset ℕ} {c : ℕ} (h : ∀ p ∈ s, c ≤ p) :
    c ^ s.card ≤ ∏ p ∈ s, p := by
  calc c ^ s.card = ∏ _p ∈ s, c := by simp
    _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod' fun p hp => h p hp

lemma three_mul_five_pow_le_prod_primes_ge_three {s : Finset ℕ} (hs : s.Nonempty)
    (h : ∀ p ∈ s, p.Prime ∧ 3 ≤ p) :
    3 * 5 ^ (s.card - 1) ≤ ∏ p ∈ s, p := by
  classical
  set m := s.min' hs
  have hm_mem : m ∈ s := Finset.min'_mem s hs
  have hm_ge3 : 3 ≤ m := (h m hm_mem).2
  have hprod : ∏ p ∈ s, p = m * ∏ p ∈ s.erase m, p := (Finset.mul_prod_erase s id hm_mem).symm
  rw [hprod]
  have hge5 : ∀ p ∈ s.erase m, 5 ≤ p := by
    intro p hp
    have hp_mem : p ∈ s := Finset.mem_of_mem_erase hp
    have hp_ne : p ≠ m := Finset.ne_of_mem_erase hp
    have hp_prime : p.Prime := (h p hp_mem).1
    have hp_gt : m < p := lt_of_le_of_ne (Finset.min'_le s p hp_mem) hp_ne.symm
    by_contra hlt
    push Not at hlt
    have hp4 : p = 4 := by omega
    rw [hp4] at hp_prime
    norm_num at hp_prime
  have hcard : (s.erase m).card = s.card - 1 := Finset.card_erase_of_mem hm_mem
  calc 3 * 5 ^ (s.card - 1)
      = 3 * 5 ^ (s.erase m).card := by rw [hcard]
    _ ≤ m * ∏ p ∈ s.erase m, p := Nat.mul_le_mul hm_ge3 (pow_le_prod_of_forall_le hge5)

lemma two_pow_add_one_le_three_pow_add_one {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (m + 1) ≤ 3 ^ m + 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have ih' := ih (by omega)
      calc 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
        _ ≤ 2 * (3 ^ k + 1) := Nat.mul_le_mul_left 2 ih'
        _ ≤ 3 ^ (k + 1) + 1 := by
          have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
          have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
          omega

lemma five_mul_two_pow_le_three_pow_add_one {m : ℕ} (hm : 2 ≤ m) :
    5 * 2 ^ (m - 1) ≤ 3 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  induction k with
  | zero => norm_num
  | succ n ih =>
    have ih' := ih (by omega)
    have hsub1 : n + 1 + 2 - 1 = (n + 2 - 1) + 1 := by omega
    rw [hsub1, pow_succ]
    have h1 : 5 * (2 ^ (n + 2 - 1) * 2) = 2 * (5 * 2 ^ (n + 2 - 1)) := by ring
    have h2 : 3 ^ (n + 1 + 2) = 3 * 3 ^ (n + 2) := by ring
    have h3 : 1 ≤ 3 ^ (n + 2) := Nat.one_le_pow _ 3 (by decide)
    omega

lemma two_pow_add_two_le_three_mul_five_pow_add_one {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (m + 2) ≤ 3 * 5 ^ (m - 1) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  induction k with
  | zero => norm_num
  | succ n ih =>
    have ih' := ih (by omega)
    have hpos : 1 ≤ 5 ^ (n + 2 - 1) := Nat.one_le_pow _ 5 (by decide)
    calc 2 ^ (n + 1 + 2 + 2)
        = 2 * 2 ^ (n + 2 + 2) := by
          rw [show n + 1 + 2 + 2 = (n + 2 + 2) + 1 by omega, pow_succ']
      _ ≤ 2 * (3 * 5 ^ (n + 2 - 1) + 1) := Nat.mul_le_mul_left 2 ih'
      _ ≤ 3 * 5 ^ (n + 1 + 2 - 1) + 1 := by
          rw [show n + 1 + 2 - 1 = (n + 2 - 1) + 1 by omega, pow_succ]
          omega

/- ### Part 2: Cyclic `PSet`-subgroups and basic monotonicity -/

/-- A subgroup `H` is a `PSet`-subgroup if every prime dividing `Nat.card H` belongs to `PSet`. -/
def IsPiSubgroup (PSet : Set ℕ) {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Nat.card H → p ∈ PSet

/-- The number of cyclic `PSet`-subgroups of a group `G`. -/
noncomputable def cycPi (G : Type*) [Group G] (PSet : Set ℕ) : ℕ :=
  Nat.card {H : Subgroup G // IsCyclic H ∧ IsPiSubgroup PSet H}

lemma cyc_eq_cycPi_univ (G : Type*) [Group G] [Fintype G] :
    Arxiv.«2604.08040».cyc G = cycPi G Set.univ := by
  unfold Arxiv.«2604.08040».cyc cycPi
  apply Nat.card_congr
  exact
    { toFun := fun ⟨H, hH⟩ => ⟨H, hH, fun _ _ _ => trivial⟩
      invFun := fun ⟨H, hH, _⟩ => ⟨H, hH⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

lemma cycPi_mono {G : Type*} [Group G] [Finite G] {PSet₁ PSet₂ : Set ℕ} (h : PSet₁ ⊆ PSet₂) :
    cycPi G PSet₁ ≤ cycPi G PSet₂ := by
  classical
  unfold cycPi
  exact Nat.card_le_card_of_injective
    (fun ⟨H, h1, h2⟩ => ⟨H, h1, fun p hp hd => h (h2 p hp hd)⟩)
    (fun ⟨_, _, _⟩ ⟨_, _, _⟩ heq => by simpa using heq)

lemma cycPi_subgroup_le {G : Type*} [Group G] [Finite G] (H : Subgroup G) (PSet : Set ℕ) :
    cycPi H PSet ≤ cycPi G PSet := by
  classical
  unfold cycPi
  refine Nat.card_le_card_of_injective (fun ⟨D, hcyc, hpi⟩ =>
    ⟨D.map H.subtype, ?_, ?_⟩) ?_
  · exact isCyclic_of_surjective _ (H.subtype.subgroupMap_surjective D)
  · intro p hp hdvd
    have hcard : Nat.card (D.map H.subtype) = Nat.card D :=
      Nat.card_congr (Subgroup.equivMapOfInjective D H.subtype Subtype.val_injective).symm.toEquiv
    rw [hcard] at hdvd
    exact hpi p hp hdvd
  · rintro ⟨D₁, _, _⟩ ⟨D₂, _, _⟩ heq
    simp only [Subtype.mk.injEq] at heq
    exact Subtype.ext (Subgroup.map_injective Subtype.val_injective heq)

lemma cyc_subgroup_le {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [Fintype H] :
    Arxiv.«2604.08040».cyc H ≤ Arxiv.«2604.08040».cyc G := by
  rw [cyc_eq_cycPi_univ, cyc_eq_cycPi_univ]
  exact cycPi_subgroup_le H Set.univ

lemma numPrimeFactors_eq_natCard (G : Type*) [Group G] [Fintype G] :
    Arxiv.«2604.08040».numPrimeFactors G = (Nat.card G).primeFactors.card := by
  simp [Arxiv.«2604.08040».numPrimeFactors, Nat.card_eq_fintype_card]

lemma cycPi_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (PSet : Set ℕ) :
    cycPi G₁ PSet = cycPi G₂ PSet := by
  unfold cycPi
  apply Nat.card_congr
  refine
    { toFun := fun ⟨H, _, hp⟩ => ⟨H.map e.toMonoidHom,
        isCyclic_of_surjective _ (e.toMonoidHom.subgroupMap_surjective H),
        fun q hq hd => by
          have hcard : Nat.card (H.map e.toMonoidHom) = Nat.card H :=
            Nat.card_congr (Subgroup.equivMapOfInjective H e.toMonoidHom e.injective).symm.toEquiv
          rw [hcard] at hd
          exact hp q hq hd⟩
      invFun := fun ⟨H, _, hp⟩ => ⟨H.map e.symm.toMonoidHom,
        isCyclic_of_surjective _ (e.symm.toMonoidHom.subgroupMap_surjective H),
        fun q hq hd => by
          have hcard : Nat.card (H.map e.symm.toMonoidHom) = Nat.card H :=
            Nat.card_congr (Subgroup.equivMapOfInjective H e.symm.toMonoidHom e.symm.injective).symm.toEquiv
          rw [hcard] at hd
          exact hp q hq hd⟩
      left_inv := fun ⟨H, _, _⟩ => by ext x; simp
      right_inv := fun ⟨H, _, _⟩ => by ext x; simp }

/- ### Part 3: Quotient lifting lemmas for cyclic subgroups -/

lemma cycPi_quotient_le {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {PSet : Set ℕ} (hN : IsPiSubgroup PSet N) :
    cycPi (G ⧸ N) PSet ≤ cycPi G PSet := by
  classical
  unfold cycPi
  let π := QuotientGroup.mk' N
  have hlift : ∀ Cbar : {H : Subgroup (G ⧸ N) // IsCyclic H ∧ IsPiSubgroup PSet H},
      ∃ C : {H : Subgroup G // IsCyclic H ∧ IsPiSubgroup PSet H}, C.1.map π = Cbar.1 := by
    rintro ⟨Cbar, hcyc, hpi⟩
    obtain ⟨gbar, hgbar⟩ := hcyc.exists_generator
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective N gbar.1
    refine ⟨⟨Subgroup.zpowers g, inferInstance, ?_⟩, ?_⟩
    · intro p hp hdvd
      let res : Subgroup.zpowers g →* Cbar :=
        (π.comp (Subgroup.zpowers g).subtype).codRestrict Cbar fun ⟨y, hy⟩ => by
          rcases hy with ⟨k, rfl⟩
          have : π (g ^ k) = (gbar.1) ^ k := by rw [map_zpow, hg]
          simpa [this] using Cbar.zpow_mem gbar.2 k
      have hker_le : Nat.card res.ker ∣ Nat.card N := by
        let φker : res.ker →* N :=
          { toFun := fun ⟨⟨y, _⟩, hy⟩ => ⟨y, by
              have : π y = 1 := congrArg Subtype.val (hy : res ⟨y, ‹_›⟩ = 1)
              exact (QuotientGroup.eq_one_iff y).mp this⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
        refine Subgroup.card_dvd_of_injective φker fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => ?_
        apply Subtype.ext; apply Subtype.ext
        exact congrArg (fun z : N => z.1) h
      have hquot_dvd : Nat.card ((Subgroup.zpowers g) ⧸ res.ker) ∣ Nat.card Cbar :=
        Subgroup.card_dvd_of_injective _ (QuotientGroup.kerLift_injective res)
      have hmul : Nat.card res.ker * Nat.card ((Subgroup.zpowers g) ⧸ res.ker) =
          Nat.card (Subgroup.zpowers g) := by
        rw [← Subgroup.index_eq_card, Subgroup.card_mul_index]
      rw [← hmul] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact hN p hp (dvd_trans h1 hker_le)
      · exact hpi p hp (dvd_trans h2 hquot_dvd)
    · ext x
      simp only [Subgroup.mem_map, Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        rw [map_zpow, hg]
        exact Cbar.zpow_mem gbar.2 k
      · intro hx
        obtain ⟨k, hk⟩ := hgbar ⟨x, hx⟩
        refine ⟨g ^ k, ⟨k, rfl⟩, ?_⟩
        rw [map_zpow, hg]
        exact congrArg Subtype.val hk
  refine Nat.card_le_card_of_injective (fun Cbar => Classical.choose (hlift Cbar)) ?_
  intro C1 C2 heq
  apply Subtype.ext
  have h1 := Classical.choose_spec (hlift C1)
  have h2 := Classical.choose_spec (hlift C2)
  dsimp only at heq
  rw [heq] at h1
  exact h1.symm.trans h2

lemma two_mul_cycPi_quotient_le_of_central_prime {G : Type*} [Group G] [Finite G]
    {x : G} {p : ℕ} (hp : p.Prime) (hx : orderOf x = p)
    (hxz : x ∈ Subgroup.center G) {PSet : Set ℕ} (hp_mem : p ∈ PSet)
    [(Subgroup.zpowers x).Normal]
    (hndvd : ¬ p ∣ Nat.card (G ⧸ Subgroup.zpowers x)) :
    2 * cycPi (G ⧸ Subgroup.zpowers x) PSet ≤ cycPi G PSet := by
  classical
  set X := Subgroup.zpowers x
  have : X.Normal := ‹_›
  let π := QuotientGroup.mk' X
  have hcardX : Nat.card X = p := by rw [Nat.card_zpowers, hx]
  have hlift : ∀ Cbar : {H : Subgroup (G ⧸ X) // IsCyclic H ∧ IsPiSubgroup PSet H},
      ∃ y : G, (Subgroup.zpowers y).map π = Cbar.1 ∧ orderOf y = Nat.card Cbar.1 := by
    rintro ⟨Cbar, hcyc, _⟩
    obtain ⟨gbar, hgbar⟩ := hcyc.exists_generator
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective X gbar.1
    set m := Nat.card Cbar
    have hm_dvd : m ∣ Nat.card (G ⧸ X) := Subgroup.card_subgroup_dvd_card Cbar
    have hcop : Nat.Coprime p m :=
      hp.coprime_iff_not_dvd.mpr fun h => hndvd (dvd_trans h hm_dvd)
    have hord_gbar : orderOf gbar.1 = m := by
      have h1 : orderOf gbar = m := by
        rw [← Nat.card_zpowers]
        have htop : Subgroup.zpowers gbar = ⊤ := by ext z; simp [hgbar z]
        rw [htop, Subgroup.card_top]
      rwa [Subgroup.orderOf_coe]
    set y := g ^ p
    have hym : y ^ m = 1 := by
      have hgm_mem : g ^ m ∈ X := by
        rw [← QuotientGroup.eq_one_iff]
        change π (g ^ m) = 1
        rw [map_pow, hg, ← hord_gbar, pow_orderOf_eq_one]
      have : (g ^ m) ^ p = 1 := by
        have hpow := pow_natCard_eq_one (⟨g ^ m, hgm_mem⟩ : X)
        rw [hcardX] at hpow
        exact congrArg Subtype.val hpow
      calc y ^ m = (g ^ p) ^ m := rfl
        _ = (g ^ m) ^ p := by rw [← pow_mul, mul_comm, pow_mul]
        _ = 1 := this
    have hord_pi_y : orderOf (π y) = m := by
      change orderOf (π (g ^ p)) = m
      rw [map_pow, hg, orderOf_pow, hord_gbar, hcop.symm.gcd_eq_one, Nat.div_one]
    have hord_y : orderOf y = m :=
      Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hym) (hord_pi_y ▸ orderOf_map_dvd π y)
    refine ⟨y, ?_, hord_y⟩
    apply Subgroup.eq_of_le_of_card_ge
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le]
      change π y ∈ Cbar
      rw [show π y = (gbar.1) ^ p by rw [map_pow, hg]]
      exact Cbar.pow_mem gbar.2 p
    · rw [MonoidHom.map_zpowers, Nat.card_zpowers, hord_pi_y]
  let f : Bool × {H : Subgroup (G ⧸ X) // IsCyclic H ∧ IsPiSubgroup PSet H} →
      {H : Subgroup G // IsCyclic H ∧ IsPiSubgroup PSet H} := fun ⟨b, Cbar⟩ =>
    let y := Classical.choose (hlift Cbar)
    have hy := Classical.choose_spec (hlift Cbar)
    have hcop : Nat.Coprime p (Nat.card Cbar.1) :=
      hp.coprime_iff_not_dvd.mpr fun h =>
        hndvd (dvd_trans h (Subgroup.card_subgroup_dvd_card Cbar.1))
    if b then
      ⟨Subgroup.zpowers y, inferInstance, fun q hq hd => by
        rw [Nat.card_zpowers, hy.2] at hd; exact Cbar.2.2 q hq hd⟩
    else
      ⟨Subgroup.zpowers (x * y), inferInstance, fun q hq hd => by
        have hcomm : Commute x y := (Subgroup.mem_center_iff.mp hxz y).symm
        have hord : orderOf (x * y) = p * Nat.card Cbar.1 := by
          rw [← hx, ← hy.2]
          exact hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [hx, hy.2])
        rw [Nat.card_zpowers, hord] at hd
        rcases hq.dvd_mul.mp hd with h1 | h2
        · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp h1) ▸ hp_mem
        · exact Cbar.2.2 q hq h2⟩
  have hf_map : ∀ b Cbar, (f (b, Cbar)).1.map π = Cbar.1 := by
    intro b Cbar
    set y := Classical.choose (hlift Cbar)
    have hy := Classical.choose_spec (hlift Cbar)
    cases b
    · dsimp [f]
      have hpx : π (x * y) = π y := by
        have hπx : π x = 1 := (QuotientGroup.eq_one_iff x).mpr (Subgroup.mem_zpowers x)
        rw [map_mul, hπx, one_mul]
      rw [MonoidHom.map_zpowers, hpx, ← MonoidHom.map_zpowers, hy.1]
    · dsimp [f]; exact hy.1
  have hf_inj : Function.Injective f := by
    rintro ⟨b₁, C₁⟩ ⟨b₂, C₂⟩ heq
    have hC : C₁ = C₂ := Subtype.ext (by rw [← hf_map b₁ C₁, heq, hf_map b₂ C₂])
    subst hC
    cases b₁ <;> cases b₂
    · rfl
    · exfalso
      have hcard := congrArg (fun H : {H : Subgroup G // _} => Nat.card H.1) heq
      set y := Classical.choose (hlift C₁)
      have hy := Classical.choose_spec (hlift C₁)
      have hcop : Nat.Coprime p (Nat.card C₁.1) :=
        hp.coprime_iff_not_dvd.mpr fun h =>
          hndvd (dvd_trans h (Subgroup.card_subgroup_dvd_card C₁.1))
      have hcomm : Commute x y := (Subgroup.mem_center_iff.mp hxz y).symm
      have hord : orderOf (x * y) = p * Nat.card C₁.1 := by
        rw [← hx, ← hy.2]
        exact hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [hx, hy.2])
      dsimp [f] at hcard
      rw [Nat.card_zpowers, Nat.card_zpowers, hord, hy.2] at hcard
      have hpos : 0 < Nat.card C₁.1 := Nat.card_pos
      have hp_gt : 1 < p := hp.one_lt
      nlinarith
    · exfalso
      have hcard := congrArg (fun H : {H : Subgroup G // _} => Nat.card H.1) heq
      set y := Classical.choose (hlift C₁)
      have hy := Classical.choose_spec (hlift C₁)
      have hcop : Nat.Coprime p (Nat.card C₁.1) :=
        hp.coprime_iff_not_dvd.mpr fun h =>
          hndvd (dvd_trans h (Subgroup.card_subgroup_dvd_card C₁.1))
      have hcomm : Commute x y := (Subgroup.mem_center_iff.mp hxz y).symm
      have hord : orderOf (x * y) = p * Nat.card C₁.1 := by
        rw [← hx, ← hy.2]
        exact hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [hx, hy.2])
      dsimp [f] at hcard
      rw [Nat.card_zpowers, Nat.card_zpowers, hord, hy.2] at hcard
      have hpos : 0 < Nat.card C₁.1 := Nat.card_pos
      have hp_gt : 1 < p := hp.one_lt
      nlinarith
    · rfl
  have hle := Nat.card_le_card_of_injective f hf_inj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hle
  exact hle

/- ### Part 4: Sylow center element, normalizer/centralizer index, and conjugate disjoint family -/

lemma exists_prime_order_comm_sylow {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G) :
    ∃ x : G, orderOf x = p ∧
      ∃ P : Sylow p G, (P : Subgroup G) ≤ Subgroup.centralizer (Subgroup.zpowers x : Set G) := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.arbitrary (Sylow p G)
  have hP_card : Nat.card P = p ^ (Nat.card G).factorization p := P.card_eq_multiplicity
  have hfac_pos : 1 ≤ (Nat.card G).factorization p :=
    (hp.dvd_iff_one_le_factorization (Nat.card_pos (α := G)).ne').mp hdvd
  have hP_gt1 : 1 < Nat.card P := by
    rw [hP_card]
    exact lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by omega) p)
  have : Nontrivial P := (Finite.one_lt_card_iff_nontrivial).mp hP_gt1
  have : Nontrivial (Subgroup.center P) := P.2.center_nontrivial
  have hZ_pgroup : IsPGroup p (Subgroup.center P) := P.2.to_subgroup (Subgroup.center P)
  have hZ_dvd : p ∣ Nat.card (Subgroup.center P) := by
    obtain ⟨k, hk⟩ := hZ_pgroup.exists_card_eq
    have hk_ne : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hk
      have := (Finite.one_lt_card_iff_nontrivial).mpr (inferInstance : Nontrivial (Subgroup.center P))
      omega
    rw [hk]
    exact dvd_pow_self p hk_ne
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_natCard p hZ_dvd
  refine ⟨((z : P) : G), ?_, P, ?_⟩
  · rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe]; exact hz
  · intro g hg y hy
    rcases hy with ⟨k, rfl⟩
    have hcomm_P : (⟨g, hg⟩ : P) * (z : P) = (z : P) * ⟨g, hg⟩ :=
      (Subgroup.mem_center_iff.mp z.2 ⟨g, hg⟩)
    have hcomm : g * ((z : P) : G) = ((z : P) : G) * g := congrArg Subtype.val hcomm_P
    exact (Commute.zpow_left hcomm.symm k).eq

lemma index_centralizer_in_normalizer_dvd_pred {G : Type*} [Group G] [Finite G]
    {x : G} {p : ℕ} (hp : p.Prime) (hx : orderOf x = p) :
    ((Subgroup.centralizer (Subgroup.zpowers x : Set G)).subgroupOf
      (sNorm (Subgroup.zpowers x))).index ∣ p - 1 := by
  set X := Subgroup.zpowers x
  have key := Subgroup.card_dvd_of_injective _ (QuotientGroup.kerLift_injective X.normalizerMonoidHom)
  rw [Subgroup.normalizerMonoidHom_ker, ← Subgroup.index_eq_card,
      IsCyclic.card_mulAut, Nat.card_zpowers, hx, Nat.totient_prime hp] at key
  exact key

/-- In a cyclic group `C`, any two subgroups of the same prime order `p` are equal. -/
lemma eq_of_le_cyclic_of_card_eq_prime {G : Type*} [Group G] [Finite G]
    {C X₁ X₂ : Subgroup G} (hC : IsCyclic C) {p : ℕ} (hp : p.Prime)
    (h1 : X₁ ≤ C) (h2 : X₂ ≤ C) (hc1 : Nat.card X₁ = p) (hc2 : Nat.card X₂ = p) :
    X₁ = X₂ := by
  obtain ⟨g, hg⟩ := hC.exists_generator
  set m := Nat.card C
  have hord_g : orderOf g = m := by
    rw [← Nat.card_zpowers]
    have htop : Subgroup.zpowers g = ⊤ := by ext z; simp [hg z]
    rw [htop, Subgroup.card_top]
  have hp_dvd : p ∣ m := hc1 ▸ Subgroup.card_dvd_of_le h1
  obtain ⟨q, hq⟩ := hp_dvd
  have hmem : ∀ {X : Subgroup G} (hX : X ≤ C), Nat.card X = p →
      ∀ y (hy : y ∈ X), (⟨y, hX hy⟩ : C) ∈ Subgroup.zpowers (g ^ q) := by
    intro X hX hcX y hy
    have hyp : (⟨y, hX hy⟩ : C) ^ p = 1 := by
      have hpow := pow_natCard_eq_one (⟨y, hy⟩ : X)
      rw [hcX] at hpow
      have hv : y ^ p = 1 := by
        have := congrArg Subtype.val hpow
        simpa using this
      exact Subtype.ext (by simp [hv])
    obtain ⟨k, hk⟩ := hg ⟨y, hX hy⟩
    dsimp only at hk
    have hdiv : m ∣ (k * (p : ℤ)).natAbs := by
      have h1' : g ^ (k * (p : ℤ)) = 1 := by
        rw [zpow_mul, hk, zpow_natCast, hyp]
      have h2' : g ^ (k * (p : ℤ)).natAbs = 1 := by
        rcases Int.natAbs_eq (k * (p : ℤ)) with hpos | hneg
        · rw [← zpow_natCast, ← hpos]; exact h1'
        · have : (g ^ (k * (p : ℤ)).natAbs)⁻¹ = 1 := by
            rw [← zpow_natCast, ← zpow_neg, ← hneg]; exact h1'
          exact inv_eq_one.mp this
      rw [← hord_g]; exact orderOf_dvd_of_pow_eq_one h2'
    have hq_dvd_k : (q : ℤ) ∣ k := by
      have hmul : p * q ∣ p * k.natAbs := by
        rw [← hq, mul_comm p k.natAbs, ← Int.natAbs_natCast p, ← Int.natAbs_mul]; exact hdiv
      have hq' : q ∣ k.natAbs := (Nat.mul_dvd_mul_iff_left hp.pos).mp hmul
      exact Int.ofNat_dvd_left.mpr hq'
    rcases hq_dvd_k with ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    dsimp only
    rw [← zpow_natCast, ← zpow_mul, hk]
  have hsub : ∀ {X : Subgroup G} (hX : X ≤ C), Nat.card X = p →
      X.subgroupOf C = Subgroup.zpowers (g ^ q) := by
    intro X hX hcX
    have hle : X.subgroupOf C ≤ Subgroup.zpowers (g ^ q) := fun ⟨y, _⟩ hyX => hmem hX hcX y hyX
    have hcard_sub : Nat.card (X.subgroupOf C) = p := by
      rw [← hcX]
      apply Nat.card_congr
      exact
        { toFun := fun ⟨⟨y, _⟩, hy⟩ => ⟨y, hy⟩
          invFun := fun ⟨y, hy⟩ => ⟨⟨y, hX hy⟩, hy⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    have hq_pos : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      exact (Nat.card_pos (α := C)).ne' hq
    have hcard_zpow : Nat.card (Subgroup.zpowers (g ^ q)) = p := by
      rw [Nat.card_zpowers, orderOf_pow, hord_g, hq,
          Nat.gcd_eq_right (dvd_mul_left q p), Nat.mul_div_cancel _ hq_pos]
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_sub, hcard_zpow])
  have heq := (hsub h1 hc1).trans (hsub h2 hc2).symm
  ext y
  constructor
  · intro hy
    have : (⟨y, h1 hy⟩ : C) ∈ X₁.subgroupOf C := hy
    rw [heq] at this
    exact this
  · intro hy
    have : (⟨y, h2 hy⟩ : C) ∈ X₂.subgroupOf C := hy
    rw [← heq] at this
    exact this

/-- If `X = ⟨x⟩` has prime order `p`, `D ≤ C_G(X)` is cyclic of order coprime to `p`,
then `X ⊔ D` is cyclic of order `p * |D|`, and `D` consists precisely of the elements of `X ⊔ D`
whose order is coprime to `p`. -/
lemma sup_zpowers_cyclic_props {G : Type*} [Group G] [Finite G]
    {x : G} {p : ℕ} (hp : p.Prime) (hx : orderOf x = p)
    {D : Subgroup G} (hD_cyc : IsCyclic D)
    (hD_comm : D ≤ Subgroup.centralizer (Subgroup.zpowers x : Set G))
    (hD_cop : ¬ p ∣ Nat.card D) :
    IsCyclic (Subgroup.zpowers x ⊔ D : Subgroup G) ∧
    Nat.card (Subgroup.zpowers x ⊔ D : Subgroup G) = p * Nat.card D ∧
    (∀ y : G, y ∈ D ↔ y ∈ (Subgroup.zpowers x ⊔ D : Subgroup G) ∧ ¬ p ∣ orderOf y) := by
  obtain ⟨d, hd⟩ := hD_cyc.exists_generator
  set d0 : G := d.1
  have hd0_mem : d0 ∈ D := d.2
  have hord_d : orderOf d0 = Nat.card D := by
    have h1 : orderOf d = Nat.card D := by
      rw [← Nat.card_zpowers]
      have htop : Subgroup.zpowers d = ⊤ := by ext z; simp [hd z]
      rw [htop, Subgroup.card_top]
    rwa [Subgroup.orderOf_coe]
  have hD_eq : D = Subgroup.zpowers d0 := by
    ext y
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := hd ⟨y, hy⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    · rintro ⟨k, rfl⟩
      exact D.zpow_mem hd0_mem k
  have hcomm : Commute x d0 := hD_comm hd0_mem x (Subgroup.mem_zpowers x)
  have hcop : Nat.Coprime (orderOf x) (orderOf d0) := by
    rw [hx, hord_d]
    exact hp.coprime_iff_not_dvd.mpr hD_cop
  have hord_xd : orderOf (x * d0) = p * Nat.card D := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hx, hord_d]
  have hsup_eq : Subgroup.zpowers x ⊔ D = Subgroup.zpowers (x * d0) := by
    apply le_antisymm
    · rw [sup_le_iff, Subgroup.zpowers_le]
      obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (p : ℤ) * u + (Nat.card D : ℤ) * v = 1 :=
        ⟨Nat.gcdA p (Nat.card D), Nat.gcdB p (Nat.card D), by
          have := Nat.gcd_eq_gcd_ab p (Nat.card D)
          rw [hp.coprime_iff_not_dvd.mpr hD_cop, Nat.cast_one] at this
          linarith⟩
      have hxd_pow : ∀ k : ℤ, (x * d0) ^ k = x ^ k * d0 ^ k := fun k => hcomm.mul_zpow k
      have hx_pow : x ^ (p : ℤ) = 1 := by rw [zpow_natCast, ← hx, pow_orderOf_eq_one]
      have hd_pow : d0 ^ (Nat.card D : ℤ) = 1 := by rw [zpow_natCast, ← hord_d, pow_orderOf_eq_one]
      constructor
      · refine ⟨(Nat.card D : ℤ) * v, ?_⟩
        dsimp only
        rw [hxd_pow, zpow_mul d0, hd_pow, one_zpow, mul_one]
        have : (Nat.card D : ℤ) * v = 1 - (p : ℤ) * u := by linarith
        rw [this, zpow_sub, zpow_one, zpow_mul, hx_pow, one_zpow, inv_one, mul_one]
      · rw [hD_eq, Subgroup.zpowers_le]
        refine ⟨(p : ℤ) * u, ?_⟩
        dsimp only
        rw [hxd_pow, zpow_mul x, hx_pow, one_zpow, one_mul]
        have : (p : ℤ) * u = 1 - (Nat.card D : ℤ) * v := by linarith
        rw [this, zpow_sub, zpow_one, zpow_mul, hd_pow, one_zpow, inv_one, mul_one]
    · rw [Subgroup.zpowers_le]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers x))
        (Subgroup.mem_sup_right hd0_mem)
  refine ⟨hsup_eq ▸ inferInstance, by rw [hsup_eq, Nat.card_zpowers, hord_xd], ?_⟩
  intro y
  constructor
  · intro hy
    refine ⟨Subgroup.mem_sup_right hy, ?_⟩
    intro hpd
    have hord_dvd : orderOf y ∣ Nat.card D := by
      have : orderOf (⟨y, hy⟩ : D) ∣ Nat.card D := orderOf_dvd_natCard _
      rwa [Subgroup.orderOf_mk] at this
    exact hD_cop (dvd_trans hpd hord_dvd)
  · rintro ⟨hy_sup, hnd⟩
    rw [hsup_eq] at hy_sup
    rcases hy_sup with ⟨k, rfl⟩
    change (x * d0) ^ k ∈ D
    have hpow : (x * d0) ^ k = x ^ k * d0 ^ k := hcomm.mul_zpow k
    have hxp : x ^ (p : ℤ) = 1 := by rw [zpow_natCast, ← hx, pow_orderOf_eq_one]
    have hdp : d0 ^ (Nat.card D : ℤ) = 1 := by rw [zpow_natCast, ← hord_d, pow_orderOf_eq_one]
    have hpk : (p : ℤ) ∣ k := by
      have h1 : ((x * d0) ^ k) ^ orderOf ((x * d0) ^ k) = 1 := pow_orderOf_eq_one _
      have h2 : (x ^ k * d0 ^ k) ^ (orderOf ((x * d0) ^ k) * Nat.card D) = 1 := by
        rw [← hpow, pow_mul, h1, one_pow]
      have hcomm_k : Commute (x ^ k) (d0 ^ k) := (hcomm.zpow_left k).zpow_right k
      rw [hcomm_k.mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at h2
      have hd_one : d0 ^ (k * ((orderOf ((x * d0) ^ k) * Nat.card D : ℕ) : ℤ)) = 1 := by
        have : k * ((orderOf ((x * d0) ^ k) * Nat.card D : ℕ) : ℤ) =
            (Nat.card D : ℤ) * (k * (orderOf ((x * d0) ^ k) : ℤ)) := by push_cast; ring
        rw [this, zpow_mul, hdp, one_zpow]
      rw [hd_one, mul_one] at h2
      have hdvd_nat : p ∣ (k * ((orderOf ((x * d0) ^ k) * Nat.card D : ℕ) : ℤ)).natAbs := by
        rw [← hx]
        apply orderOf_dvd_of_pow_eq_one
        rcases Int.natAbs_eq (k * ((orderOf ((x * d0) ^ k) * Nat.card D : ℕ) : ℤ)) with hp' | hn'
        · rw [← zpow_natCast, ← hp']; exact h2
        · have : (x ^ (k * ((orderOf ((x * d0) ^ k) * Nat.card D : ℕ) : ℤ)).natAbs)⁻¹ = 1 := by
            rw [← zpow_natCast, ← zpow_neg, ← hn']; exact h2
          exact inv_eq_one.mp this
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd_nat
      rcases hp.dvd_mul.mp hdvd_nat with hk_p | hrest
      · exact Int.ofNat_dvd_left.mpr hk_p
      · rcases hp.dvd_mul.mp hrest with hord_p | hD_p
        · exact absurd hord_p hnd
        · exact absurd hD_p hD_cop
    rcases hpk with ⟨t, rfl⟩
    rw [hpow, zpow_mul, hxp, one_zpow, one_mul]
    exact D.zpow_mem hd0_mem _

/-- Core disjoint conjugate counting lemma. -/
lemma card_conj_zpowers_mul_cycPi {G : Type*} [Group G] [Finite G]
    {x : G} {p : ℕ} (hp : p.Prime) (hx : orderOf x = p)
    (PSet' : Set ℕ) (hp_not : p ∉ PSet') :
    let X := Subgroup.zpowers x
    let H := Subgroup.centralizer (X : Set G)
    let N := sNorm X
    N.index * cycPi H PSet' ≤
      Nat.card {C : Subgroup G // IsCyclic C ∧ IsPiSubgroup (insert p PSet') C ∧
        p ∣ Nat.card C ∧ ∀ q, q.Prime → q ∣ Nat.card C → q ∣ Nat.card H} ∧
    (N.index + 1) * cycPi H PSet' ≤
      Nat.card {C : Subgroup G // IsCyclic C ∧ IsPiSubgroup (insert p PSet') C ∧
        ∀ q, q.Prime → q ∣ Nat.card C → q ∣ Nat.card H} := by
  classical
  intro X H N
  let S₁ := {C : Subgroup G // IsCyclic C ∧ IsPiSubgroup (insert p PSet') C ∧
    p ∣ Nat.card C ∧ ∀ q, q.Prime → q ∣ Nat.card C → q ∣ Nat.card H}
  let S₀ := {C : Subgroup G // IsCyclic C ∧ IsPiSubgroup (insert p PSet') C ∧
    ¬ p ∣ Nat.card C ∧ ∀ q, q.Prime → q ∣ Nat.card C → q ∣ Nat.card H}
  let S := {C : Subgroup G // IsCyclic C ∧ IsPiSubgroup (insert p PSet') C ∧
    ∀ q, q.Prime → q ∣ Nat.card C → q ∣ Nat.card H}
  have h1 : N.index * cycPi H PSet' ≤ Nat.card S₁ := by
    let f : (G ⧸ N) × {D : Subgroup H // IsCyclic D ∧ IsPiSubgroup PSet' D} → S₁ :=
      fun ⟨gN, ⟨D, hD_cyc, hD_pi⟩⟩ =>
        let g := gN.out
        let D' := D.map H.subtype
        have hD'_cyc : IsCyclic D' := isCyclic_of_surjective _ (H.subtype.subgroupMap_surjective D)
        have hD'_card : Nat.card D' = Nat.card D :=
          Nat.card_congr (Subgroup.equivMapOfInjective D H.subtype Subtype.val_injective).symm.toEquiv
        have hD'_le : D' ≤ H := by
          intro y hy; rcases hy with ⟨z, _, rfl⟩; exact z.2
        have hD'_ndvd : ¬ p ∣ Nat.card D' := by
          rw [hD'_card]; intro h; exact hp_not (hD_pi p hp h)
        have hsup := sup_zpowers_cyclic_props hp hx hD'_cyc hD'_le hD'_ndvd
        let C := (X ⊔ D').map (MulAut.conj g).toMonoidHom
        have hC_card : Nat.card C = p * Nat.card D := by
          have h1' : Nat.card C = Nat.card (X ⊔ D' : Subgroup G) :=
            Nat.card_congr (Subgroup.equivMapOfInjective (X ⊔ D') (MulAut.conj g).toMonoidHom
              (MulAut.conj g).injective).symm.toEquiv
          rw [h1', hsup.2.1, hD'_card]
        have : IsCyclic (X ⊔ D' : Subgroup G) := hsup.1
        ⟨C,
         isCyclic_of_surjective _ ((MulAut.conj g).toMonoidHom.subgroupMap_surjective (X ⊔ D')),
         fun q hq hd => by
           rw [hC_card] at hd
           rcases hq.dvd_mul.mp hd with hq1 | hq2
           · left; exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hq1
           · right; exact hD_pi q hq hq2,
         by rw [hC_card]; exact dvd_mul_right p _,
         fun q hq hd => by
           rw [hC_card] at hd
           rcases hq.dvd_mul.mp hd with hq1 | hq2
           · have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp hq1
             subst hqp
             have hX_le : X ≤ H := by
               intro y hy z hz
               rcases hy with ⟨k, rfl⟩; rcases hz with ⟨l, rfl⟩
               exact ((Commute.refl x).zpow_left l).zpow_right k
             have hX_dvd := Subgroup.card_dvd_of_le hX_le
             rw [Nat.card_zpowers, hx] at hX_dvd
             exact hX_dvd
           · exact dvd_trans hq2 (Subgroup.card_subgroup_dvd_card D)⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨gN₁, ⟨D₁, hD₁_cyc, hD₁_pi⟩⟩ ⟨gN₂, ⟨D₂, hD₂_cyc, hD₂_pi⟩⟩ heq
      have hC_eq : (f (gN₁, ⟨D₁, hD₁_cyc, hD₁_pi⟩)).1 = (f (gN₂, ⟨D₂, hD₂_cyc, hD₂_pi⟩)).1 :=
        congrArg Subtype.val heq
      set g₁ := gN₁.out
      set g₂ := gN₂.out
      set D₁' := D₁.map H.subtype
      set D₂' := D₂.map H.subtype
      have hX1_le : X.map (MulAut.conj g₁).toMonoidHom ≤ (X ⊔ D₁').map (MulAut.conj g₁).toMonoidHom :=
        Subgroup.map_mono le_sup_left
      have hX2_le : X.map (MulAut.conj g₂).toMonoidHom ≤ (X ⊔ D₂').map (MulAut.conj g₂).toMonoidHom :=
        Subgroup.map_mono le_sup_left
      have hX1_card : Nat.card (X.map (MulAut.conj g₁).toMonoidHom) = p := by
        rw [Nat.card_congr (Subgroup.equivMapOfInjective X (MulAut.conj g₁).toMonoidHom
          (MulAut.conj g₁).injective).symm.toEquiv, Nat.card_zpowers, hx]
      have hX2_card : Nat.card (X.map (MulAut.conj g₂).toMonoidHom) = p := by
        rw [Nat.card_congr (Subgroup.equivMapOfInjective X (MulAut.conj g₂).toMonoidHom
          (MulAut.conj g₂).injective).symm.toEquiv, Nat.card_zpowers, hx]
      have hX_conj_eq : X.map (MulAut.conj g₁).toMonoidHom = X.map (MulAut.conj g₂).toMonoidHom :=
        eq_of_le_cyclic_of_card_eq_prime (f (gN₁, ⟨D₁, hD₁_cyc, hD₁_pi⟩)).2.1 hp
          hX1_le (hC_eq.symm ▸ hX2_le) hX1_card hX2_card
      have hgN_eq : gN₁ = gN₂ := by
        rw [← QuotientGroup.out_eq' gN₁, ← QuotientGroup.out_eq' gN₂, QuotientGroup.eq]
        change g₁⁻¹ * g₂ ∈ N
        rw [Subgroup.mem_normalizer_iff]
        intro y
        have hmem : ∀ z, z ∈ X.map (MulAut.conj g₁).toMonoidHom ↔
            z ∈ X.map (MulAut.conj g₂).toMonoidHom := fun z => by rw [hX_conj_eq]
        have h1' := hmem (g₂ * y * g₂⁻¹)
        simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h1'
        constructor
        · intro hy
          have hr : ∃ a ∈ X, g₂ * a * g₂⁻¹ = g₂ * y * g₂⁻¹ := ⟨y, hy, rfl⟩
          obtain ⟨a, ha, haeq⟩ := h1'.mpr hr
          have : g₁⁻¹ * g₂ * y * (g₁⁻¹ * g₂)⁻¹ = a := by
            have := congrArg (fun t => g₁⁻¹ * t * g₁) haeq
            simpa [mul_assoc] using this.symm
          rwa [this]
        · intro hy
          have hl : ∃ a ∈ X, g₁ * a * g₁⁻¹ = g₂ * y * g₂⁻¹ := by
            refine ⟨g₁⁻¹ * g₂ * y * (g₁⁻¹ * g₂)⁻¹, hy, ?_⟩
            simp [mul_assoc]
          obtain ⟨a, ha, haeq⟩ := h1'.mp hl
          have : y = a := by
            have := congrArg (fun t => g₂⁻¹ * t * g₂) haeq
            simpa [mul_assoc] using this.symm
          rwa [this]
      subst hgN_eq
      dsimp [f] at hC_eq
      have hsup_eq : X ⊔ D₁' = X ⊔ D₂' :=
        Subgroup.map_injective (MulAut.conj gN₁.out).injective hC_eq
      have hD₁'_cyc : IsCyclic D₁' := isCyclic_of_surjective _ (H.subtype.subgroupMap_surjective D₁)
      have hD₂'_cyc : IsCyclic D₂' := isCyclic_of_surjective _ (H.subtype.subgroupMap_surjective D₂)
      have hD₁'_le : D₁' ≤ H := by intro y hy; rcases hy with ⟨z, _, rfl⟩; exact z.2
      have hD₂'_le : D₂' ≤ H := by intro y hy; rcases hy with ⟨z, _, rfl⟩; exact z.2
      have hD₁'_nd : ¬ p ∣ Nat.card D₁' := by
        rw [Nat.card_congr (Subgroup.equivMapOfInjective D₁ H.subtype Subtype.val_injective).symm.toEquiv]
        intro h; exact hp_not (hD₁_pi p hp h)
      have hD₂'_nd : ¬ p ∣ Nat.card D₂' := by
        rw [Nat.card_congr (Subgroup.equivMapOfInjective D₂ H.subtype Subtype.val_injective).symm.toEquiv]
        intro h; exact hp_not (hD₂_pi p hp h)
      have hp1 := (sup_zpowers_cyclic_props hp hx hD₁'_cyc hD₁'_le hD₁'_nd).2.2
      have hp2 := (sup_zpowers_cyclic_props hp hx hD₂'_cyc hD₂'_le hD₂'_nd).2.2
      have hD'_eq : D₁' = D₂' := by
        ext y; rw [hp1 y, hp2 y, hsup_eq]
      have hD_eq : D₁ = D₂ := Subgroup.map_injective Subtype.val_injective hD'_eq
      subst hD_eq
      rfl
    have hle := Nat.card_le_card_of_injective f hf_inj
    rw [Nat.card_prod, ← Subgroup.index_eq_card] at hle
    exact hle
  have h0 : cycPi H PSet' ≤ Nat.card S₀ := by
    let g : {D : Subgroup H // IsCyclic D ∧ IsPiSubgroup PSet' D} → S₀ :=
      fun ⟨D, hD_cyc, hD_pi⟩ =>
        have hcard : Nat.card (D.map H.subtype) = Nat.card D :=
          Nat.card_congr (Subgroup.equivMapOfInjective D H.subtype Subtype.val_injective).symm.toEquiv
        ⟨D.map H.subtype,
         isCyclic_of_surjective _ (H.subtype.subgroupMap_surjective D),
         fun q hq hd => by rw [hcard] at hd; exact Or.inr (hD_pi q hq hd),
         fun hd => by rw [hcard] at hd; exact hp_not (hD_pi p hp hd),
         fun q hq hd => by rw [hcard] at hd; exact dvd_trans hd (Subgroup.card_subgroup_dvd_card D)⟩
    have hg_inj : Function.Injective g := by
      rintro ⟨D₁, _, _⟩ ⟨D₂, _, _⟩ heq
      have hmap : D₁.map H.subtype = D₂.map H.subtype := congrArg Subtype.val heq
      exact Subtype.ext (Subgroup.map_injective Subtype.val_injective hmap)
    exact Nat.card_le_card_of_injective g hg_inj
  have hsum : Nat.card S₁ + Nat.card S₀ ≤ Nat.card S := by
    let incl : S₁ ⊕ S₀ → S := fun z =>
      match z with
      | Sum.inl ⟨C, h1', h2', _, h4'⟩ => ⟨C, h1', h2', h4'⟩
      | Sum.inr ⟨C, h1', h2', _, h4'⟩ => ⟨C, h1', h2', h4'⟩
    have hinj : Function.Injective incl := by
      rintro (⟨C₁, _, _, hp₁, _⟩ | ⟨C₁, _, _, hnp₁, _⟩) (⟨C₂, _, _, hp₂, _⟩ | ⟨C₂, _, _, hnp₂, _⟩) heq
      · have hC : C₁ = C₂ := congrArg Subtype.val heq; subst hC; rfl
      · have hC : C₁ = C₂ := congrArg Subtype.val heq; subst hC; exact absurd hp₁ hnp₂
      · have hC : C₁ = C₂ := congrArg Subtype.val heq; subst hC; exact absurd hp₂ hnp₁
      · have hC : C₁ = C₂ := congrArg Subtype.val heq; subst hC; rfl
    have hle := Nat.card_le_card_of_injective incl hinj
    rwa [Nat.card_sum] at hle
  refine ⟨h1, ?_⟩
  calc (N.index + 1) * cycPi H PSet' = N.index * cycPi H PSet' + cycPi H PSet' := by ring
    _ ≤ Nat.card S₁ + Nat.card S₀ := Nat.add_le_add h1 h0
    _ ≤ Nat.card S := hsum

/- ### Part 5: Master Lemma 1 (`cycPi G PSet ≥ 2 ^ |π(G) ∩ PSet|`) and Master Lemma 2 -/

/-- Master Lemma 1: For every finite group `G` and every set of primes `PSet`,
`2 ^ |π(G) ∩ PSet| ≤ cycPi G PSet`. -/
theorem two_pow_le_cycPi.{u} :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G], Nat.card G = n →
      ∀ (PSet : Set ℕ) [DecidablePred (· ∈ PSet)],
        2 ^ ((Nat.card G).primeFactors.filter (· ∈ PSet)).card ≤ cycPi G PSet := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard PSet _
    classical
    set S := (Nat.card G).primeFactors.filter (· ∈ PSet)
    by_cases hS : S.Nonempty
    · set p := S.min' hS
      have hp_mem : p ∈ S := Finset.min'_mem S hS
      have hp_pf : p ∈ (Nat.card G).primeFactors := (Finset.mem_filter.mp hp_mem).1
      have hp_Pi : p ∈ PSet := (Finset.mem_filter.mp hp_mem).2
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
      have hp_dvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp_pf
      have hp_min : ∀ q ∈ S, p ≤ q := fun q hq => Finset.min'_le S q hq
      obtain ⟨x, hx, _, _⟩ := exists_prime_order_comm_sylow hp hp_dvd
      set X := Subgroup.zpowers x
      set H := Subgroup.centralizer (X : Set G)
      set N := sNorm X
      have hX_card : Nat.card X = p := by rw [Nat.card_zpowers, hx]
      by_cases hH_top : H = ⊤
      · have hxz : x ∈ Subgroup.center G := by
          rw [Subgroup.mem_center_iff]
          intro g
          have hg : g ∈ H := by rw [hH_top]; trivial
          exact (hg x (Subgroup.mem_zpowers x)).symm
        have : X.Normal := by
          constructor
          intro y hy g
          rcases hy with ⟨k, rfl⟩
          have hc : Commute g (x ^ k) := Commute.zpow_right (Subgroup.mem_center_iff.mp hxz g) k
          rw [hc.eq, mul_inv_cancel_right]; exact ⟨k, rfl⟩
        have hquot_lt : Nat.card (G ⧸ X) < n := by
          have hmul : Nat.card X * Nat.card (G ⧸ X) = Nat.card G := by
            rw [← Subgroup.index_eq_card, Subgroup.card_mul_index]
          rw [hX_card, hcard] at hmul
          have hpos : 0 < Nat.card (G ⧸ X) := Nat.card_pos
          have hp_gt : 1 < p := hp.one_lt
          nlinarith
        have hX_pi : IsPiSubgroup PSet X := fun q hq hd => by
          rw [hX_card] at hd
          exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd) ▸ hp_Pi
        by_cases hp_quot : p ∣ Nat.card (G ⧸ X)
        · have hpf_eq : (Nat.card (G ⧸ X)).primeFactors = (Nat.card G).primeFactors := by
            have hmul : p * Nat.card (G ⧸ X) = Nat.card G := by
              rw [← hX_card, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
            rw [← hmul, Nat.primeFactors_mul hp.ne_zero (Nat.card_pos (α := G ⧸ X)).ne']
            ext q
            simp only [Finset.mem_union, hp.primeFactors, Finset.mem_singleton]
            constructor
            · intro hq; right; exact hq
            · rintro (rfl | hq)
              · exact Nat.mem_primeFactors.mpr ⟨hp, hp_quot, (Nat.card_pos (α := G ⧸ X)).ne'⟩
              · exact hq
          have hIH := ih (Nat.card (G ⧸ X)) hquot_lt (G ⧸ X) rfl PSet
          rw [hpf_eq] at hIH
          exact le_trans hIH (cycPi_quotient_le X hX_pi)
        · have hpf_eq : (Nat.card (G ⧸ X)).primeFactors.filter (· ∈ PSet) = S.erase p := by
            have hmul : p * Nat.card (G ⧸ X) = Nat.card G := by
              rw [← hX_card, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
            ext q
            simp only [S, Finset.mem_erase, Finset.mem_filter, Nat.mem_primeFactors]
            constructor
            · rintro ⟨⟨hq, hqd, _⟩, hqPi⟩
              exact ⟨fun hqp => hp_quot (hqp ▸ hqd),
                ⟨hq, dvd_trans hqd (by rw [← hmul]; exact dvd_mul_left _ _), (Nat.card_pos (α := G)).ne'⟩, hqPi⟩
            · rintro ⟨hqne, ⟨hq, hqd, _⟩, hqPi⟩
              rw [← hmul] at hqd
              rcases hq.dvd_mul.mp hqd with hqp | hqg
              · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp) hqne
              · exact ⟨⟨hq, hqg, (Nat.card_pos (α := G ⧸ X)).ne'⟩, hqPi⟩
          have hIH := ih (Nat.card (G ⧸ X)) hquot_lt (G ⧸ X) rfl PSet
          rw [hpf_eq, Finset.card_erase_of_mem hp_mem] at hIH
          have hdouble := two_mul_cycPi_quotient_le_of_central_prime hp hx hxz hp_Pi hp_quot
          have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS
          calc 2 ^ S.card = 2 * 2 ^ (S.card - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel hS_pos]
            _ ≤ 2 * cycPi (G ⧸ X) PSet := Nat.mul_le_mul_left 2 hIH
            _ ≤ cycPi G PSet := hdouble
      · have hH_lt : Nat.card H < n := by
          rw [← hcard]
          have hmul : Nat.card H * H.index = Nat.card G := H.card_mul_index
          have hidx_gt : 1 < H.index := by
            have hne1 : H.index ≠ 1 := fun h => hH_top (Subgroup.index_eq_one.mp h)
            have hpos : 0 < H.index := Subgroup.index_ne_zero_of_finite.bot_lt
            omega
          have hpos : 0 < Nat.card H := Nat.card_pos
          nlinarith
        let PSet' : Set ℕ := PSet \ {p}
        have hp_not : p ∉ PSet' := fun h => h.2 rfl
        have hH_le_N : H ≤ N := Subgroup.centralizer_le_normalizer (X : Set G)
        have hN_card_eq : Nat.card H * (H.subgroupOf N).index = Nat.card N := by
          have := (H.subgroupOf N).card_mul_index
          have heq : Nat.card (H.subgroupOf N) = Nat.card H := by
            apply Nat.card_congr
            exact
              { toFun := fun ⟨⟨y, _⟩, hy⟩ => ⟨y, hy⟩
                invFun := fun ⟨y, hy⟩ => ⟨⟨y, hH_le_N hy⟩, hy⟩
                left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                right_inv := fun ⟨_, _⟩ => rfl }
          rwa [heq] at this
        have hNH_dvd : (H.subgroupOf N).index ∣ p - 1 := index_centralizer_in_normalizer_dvd_pred hp hx
        set S1 := S.filter (fun q => q ∣ Nat.card H)
        set T := S.filter (fun q => ¬ q ∣ Nat.card H)
        have hcard_split : S.card = S1.card + T.card :=
          (Finset.card_filter_add_card_filter_not (fun q => q ∣ Nat.card H)).symm
        have hp_dvd_H : p ∣ Nat.card H := by
          have hX_le : X ≤ H := fun y hy z hz => by
            rcases hy with ⟨k, rfl⟩; rcases hz with ⟨l, rfl⟩
            exact ((Commute.refl x).zpow_left l).zpow_right k
          have := Subgroup.card_dvd_of_le hX_le
          rwa [hX_card] at this
        have hp_S1 : p ∈ S1 := Finset.mem_filter.mpr ⟨hp_mem, hp_dvd_H⟩
        have hT_props : ∀ q ∈ T, q.Prime ∧ 3 ≤ q ∧ q ∣ N.index := by
          intro q hq
          have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
          have hq_ndvd_H : ¬ q ∣ Nat.card H := (Finset.mem_filter.mp hq).2
          have hq_pf : q ∈ (Nat.card G).primeFactors := (Finset.mem_filter.mp hqS).1
          have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
          have hq_dvd_G : q ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hq_pf
          have hq_ge : p ≤ q := hp_min q hqS
          have hq_ne_p : q ≠ p := fun h => hq_ndvd_H (h ▸ hp_dvd_H)
          have hq_ge3 : 3 ≤ q := by have := hp.two_le; omega
          have hq_ndvd_NH : ¬ q ∣ (H.subgroupOf N).index := fun h => by
            have h1 := dvd_trans h hNH_dvd
            have h2 := Nat.le_of_dvd (by have := hp.two_le; omega) h1
            omega
          have hq_ndvd_N : ¬ q ∣ Nat.card N := fun h => by
            rw [← hN_card_eq] at h
            rcases hq_prime.dvd_mul.mp h with h1 | h2
            · exact hq_ndvd_H h1
            · exact hq_ndvd_NH h2
          have hq_dvd_idx : q ∣ N.index := by
            rw [← N.card_mul_index] at hq_dvd_G
            exact (hq_prime.dvd_mul.mp hq_dvd_G).resolve_left hq_ndvd_N
          exact ⟨hq_prime, hq_ge3, hq_dvd_idx⟩
        have hH_pf : (Nat.card H).primeFactors.filter (· ∈ PSet') = S1.erase p := by
          ext q
          simp only [S1, S, PSet', Finset.mem_erase, Finset.mem_filter, Nat.mem_primeFactors,
            Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨⟨hq, hqd, _⟩, hqPi, hqne⟩
            exact ⟨hqne, ⟨⟨hq, dvd_trans hqd (Subgroup.card_subgroup_dvd_card H),
              (Nat.card_pos (α := G)).ne'⟩, hqPi⟩, hqd⟩
          · rintro ⟨hqne, ⟨⟨hq, _, _⟩, hqPi⟩, hqd⟩
            exact ⟨⟨hq, hqd, (Nat.card_pos (α := H)).ne'⟩, hqPi, hqne⟩
        have hIH := ih (Nat.card H) hH_lt H rfl PSet'
        rw [hH_pf, Finset.card_erase_of_mem hp_S1] at hIH
        have hcount := (card_conj_zpowers_mul_cycPi hp hx PSet' hp_not).2
        have hsub : Nat.card {C : Subgroup G // IsCyclic C ∧ IsPiSubgroup (insert p PSet') C ∧
            ∀ q, q.Prime → q ∣ Nat.card C → q ∣ Nat.card H} ≤ cycPi G PSet := by
          unfold cycPi
          let incl : {C : Subgroup G // IsCyclic C ∧ IsPiSubgroup (insert p PSet') C ∧
              ∀ q, q.Prime → q ∣ Nat.card C → q ∣ Nat.card H} →
              {C : Subgroup G // IsCyclic C ∧ IsPiSubgroup PSet C} :=
            fun ⟨C, h1, h2, _⟩ => ⟨C, h1, fun q hq hd =>
              (h2 q hq hd).elim (fun hqp => hqp ▸ hp_Pi) (fun hq' => hq'.1)⟩
          exact Nat.card_le_card_of_injective incl
            fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ heq =>
              Subtype.ext (congrArg (fun x : {C : Subgroup G // IsCyclic C ∧ IsPiSubgroup PSet C} => x.1) heq)
        have hbound : (N.index + 1) * 2 ^ (S1.card - 1) ≤ cycPi G PSet :=
          le_trans (Nat.mul_le_mul_left _ hIH) (le_trans hcount hsub)
        have hS1_pos : 1 ≤ S1.card := Finset.card_pos.mpr ⟨p, hp_S1⟩
        by_cases hT_empty : T.card = 0
        · have hN_pos : 1 ≤ N.index := Subgroup.index_ne_zero_of_finite.bot_lt
          calc 2 ^ S.card = 2 ^ S1.card := by rw [hcard_split, hT_empty, add_zero]
            _ = 2 * 2 ^ (S1.card - 1) := by rw [← pow_succ', Nat.sub_add_cancel hS1_pos]
            _ ≤ (N.index + 1) * 2 ^ (S1.card - 1) := Nat.mul_le_mul_right _ (by omega)
            _ ≤ cycPi G PSet := hbound
        · have hT_pos : 1 ≤ T.card := by omega
          have hprod_dvd : (∏ q ∈ T, q) ∣ N.index :=
            prod_primes_dvd_of_forall_dvd fun q hq => ⟨(hT_props q hq).1, (hT_props q hq).2.2⟩
          have hN_pos : 0 < N.index := Subgroup.index_ne_zero_of_finite.bot_lt
          have hN_ge : 3 ^ T.card ≤ N.index :=
            le_trans (pow_le_prod_of_forall_le fun q hq => (hT_props q hq).2.1)
              (Nat.le_of_dvd hN_pos hprod_dvd)
          have h2pow : 2 ^ (T.card + 1) ≤ N.index + 1 :=
            le_trans (two_pow_add_one_le_three_pow_add_one hT_pos) (by omega)
          calc 2 ^ S.card = 2 ^ (T.card + 1) * 2 ^ (S1.card - 1) := by
                rw [← pow_add]; congr 1; omega
            _ ≤ (N.index + 1) * 2 ^ (S1.card - 1) := Nat.mul_le_mul_right _ h2pow
            _ ≤ cycPi G PSet := hbound
    · have hS0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS)
      rw [hS0, pow_zero]
      have : Nonempty {H : Subgroup G // IsCyclic H ∧ IsPiSubgroup PSet H} :=
        ⟨⟨⊥, inferInstance, fun p hp hd => by
          rw [Subgroup.card_bot] at hd
          exact absurd (Nat.dvd_one.mp hd) hp.ne_one⟩⟩
      exact Nat.card_pos

/-- Master Lemma 2: Counting cyclic subgroups of order divisible by a prime `r`, keeping the
index factor of any overgroup `M` of `N_G(⟨y⟩)`. -/
lemma card_cyc_div_prime_ge {G : Type*} [Group G] [Finite G]
    {y : G} {r : ℕ} (hr : r.Prime) (hy : orderOf y = r)
    (M : Subgroup G) (hNM : sNorm (Subgroup.zpowers y) ≤ M)
    (hM_cop : ∀ q, q.Prime → r < q → ¬ q ∣ M.index) :
    M.index * 2 ^ ((Nat.card G).primeFactors.filter (fun q => r < q)).card ≤
      Nat.card {C : Subgroup G // IsCyclic C ∧ r ∣ Nat.card C} := by
  classical
  set Y := Subgroup.zpowers y
  set H := Subgroup.centralizer (Y : Set G)
  set N := sNorm Y
  let PSet' : Set ℕ := {q | r < q}
  have hr_not : r ∉ PSet' := lt_irrefl r
  have hcount := (card_conj_zpowers_mul_cycPi hr hy PSet' hr_not).1
  have hsub : Nat.card {C : Subgroup G // IsCyclic C ∧ IsPiSubgroup (insert r PSet') C ∧
      r ∣ Nat.card C ∧ ∀ q, q.Prime → q ∣ Nat.card C → q ∣ Nat.card H} ≤
      Nat.card {C : Subgroup G // IsCyclic C ∧ r ∣ Nat.card C} :=
    Nat.card_le_card_of_injective (fun ⟨C, h1, _, h3, _⟩ => ⟨C, h1, h3⟩)
      (fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ heq => by simpa using heq)
  set S := (Nat.card G).primeFactors.filter (fun q => r < q)
  set S1 := S.filter (fun q => q ∣ Nat.card H)
  set T := S.filter (fun q => ¬ q ∣ Nat.card H)
  have hcard_split : S.card = S1.card + T.card :=
    (Finset.card_filter_add_card_filter_not (fun q => q ∣ Nat.card H)).symm
  have hH_pf : (Nat.card H).primeFactors.filter (· ∈ PSet') = S1 := by
    ext q
    simp only [S1, S, PSet', Finset.mem_filter, Nat.mem_primeFactors, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hq, hqd, _⟩, hqr⟩
      exact ⟨⟨⟨hq, dvd_trans hqd (Subgroup.card_subgroup_dvd_card H),
        (Nat.card_pos (α := G)).ne'⟩, hqr⟩, hqd⟩
    · rintro ⟨⟨⟨hq, _, _⟩, hqr⟩, hqd⟩
      exact ⟨⟨hq, hqd, (Nat.card_pos (α := H)).ne'⟩, hqr⟩
  have hIH := two_pow_le_cycPi (Nat.card H) H rfl PSet'
  rw [hH_pf] at hIH
  have hidx_mul : M.index * (N.subgroupOf M).index = N.index := by
    have h1 := N.card_mul_index
    have h2 := M.card_mul_index
    have h3 := (N.subgroupOf M).card_mul_index
    have heq : Nat.card (N.subgroupOf M) = Nat.card N := by
      apply Nat.card_congr
      exact
        { toFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
          invFun := fun ⟨z, hz⟩ => ⟨⟨z, hNM hz⟩, hz⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [heq] at h3
    have h4 : Nat.card N * (M.index * (N.subgroupOf M).index) = Nat.card N * N.index := by
      calc Nat.card N * (M.index * (N.subgroupOf M).index)
          = (Nat.card N * (N.subgroupOf M).index) * M.index := by ring
        _ = Nat.card M * M.index := by rw [h3]
        _ = Nat.card G := h2
        _ = Nat.card N * N.index := h1.symm
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h4
  have hH_le_N : H ≤ N := Subgroup.centralizer_le_normalizer (Y : Set G)
  have hN_card_eq : Nat.card H * (H.subgroupOf N).index = Nat.card N := by
    have := (H.subgroupOf N).card_mul_index
    have heq : Nat.card (H.subgroupOf N) = Nat.card H := by
      apply Nat.card_congr
      exact
        { toFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
          invFun := fun ⟨z, hz⟩ => ⟨⟨z, hH_le_N hz⟩, hz⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rwa [heq] at this
  have hNH_dvd : (H.subgroupOf N).index ∣ r - 1 := index_centralizer_in_normalizer_dvd_pred hr hy
  have hT_props : ∀ q ∈ T, q.Prime ∧ 2 ≤ q ∧ q ∣ (N.subgroupOf M).index := by
    intro q hq
    have hqS := (Finset.mem_filter.mp hq).1
    have hq_ndH := (Finset.mem_filter.mp hq).2
    have hq_pf := (Finset.mem_filter.mp hqS).1
    have hq_gt : r < q := (Finset.mem_filter.mp hqS).2
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    have hq_dvd_G : q ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hq_pf
    have hq_ndNH : ¬ q ∣ (H.subgroupOf N).index := fun h => by
      have h1 := Nat.le_of_dvd (by have := hr.two_le; omega) (dvd_trans h hNH_dvd)
      omega
    have hq_ndN : ¬ q ∣ Nat.card N := fun h => by
      rw [← hN_card_eq] at h
      rcases hq_prime.dvd_mul.mp h with h1 | h2
      · exact hq_ndH h1
      · exact hq_ndNH h2
    have hq_dvd_Nidx : q ∣ N.index := by
      rw [← N.card_mul_index] at hq_dvd_G
      exact (hq_prime.dvd_mul.mp hq_dvd_G).resolve_left hq_ndN
    rw [← hidx_mul] at hq_dvd_Nidx
    have hq_dvd_NM : q ∣ (N.subgroupOf M).index :=
      (hq_prime.dvd_mul.mp hq_dvd_Nidx).resolve_left (hM_cop q hq_prime hq_gt)
    exact ⟨hq_prime, hq_prime.two_le, hq_dvd_NM⟩
  have hprod_dvd : (∏ q ∈ T, q) ∣ (N.subgroupOf M).index :=
    prod_primes_dvd_of_forall_dvd fun q hq => ⟨(hT_props q hq).1, (hT_props q hq).2.2⟩
  have hNM_ge : 2 ^ T.card ≤ (N.subgroupOf M).index :=
    le_trans (pow_le_prod_of_forall_le fun q hq => (hT_props q hq).2.1)
      (Nat.le_of_dvd Subgroup.index_ne_zero_of_finite.bot_lt hprod_dvd)
  calc M.index * 2 ^ S.card
      = M.index * (2 ^ T.card * 2 ^ S1.card) := by rw [hcard_split, pow_add, mul_comm (2 ^ S1.card)]
    _ = (M.index * 2 ^ T.card) * 2 ^ S1.card := by ring
    _ ≤ (M.index * (N.subgroupOf M).index) * cycPi H PSet' :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hNM_ge) hIH
    _ = N.index * cycPi H PSet' := by rw [hidx_mul]
    _ ≤ Nat.card {C : Subgroup G // IsCyclic C ∧ r ∣ Nat.card C} := le_trans hcount hsub

/- ### Part 6: Theorem 3.1 (`nilpotent_of_cyc_lt`) -/

lemma isNilpotent_of_primeFactors_card_le_one {G : Type*} [Group G] [Finite G]
    (h : (Nat.card G).primeFactors.card ≤ 1) : Group.IsNilpotent G := by
  by_cases h0 : (Nat.card G).primeFactors.card = 0
  · have h1 : Nat.card G = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hmem : p ∈ (Nat.card G).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpd, (Nat.card_pos (α := G)).ne'⟩
      have := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    have : Subsingleton G := (Finite.card_le_one_iff_subsingleton).mp (by omega)
    infer_instance
  · have hcard1 : (Nat.card G).primeFactors.card = 1 := by omega
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ (Nat.card G).primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    have hpg : IsPGroup p G := by
      apply IsPGroup.of_card (n := (Nat.card G).factorization p)
      have hprod := Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := G)).ne'
      have hsupp : (Nat.card G).factorization.support = {p} := by
        rw [Nat.support_factorization, hp_eq]
      rw [Finsupp.prod, hsupp, Finset.prod_singleton] at hprod
      exact hprod.symm
    exact hpg.isNilpotent

theorem five_mul_two_pow_le_cyc_of_not_isNilpotent.{u} :
    ∀ (n : ℕ) (G : Type u) [Group G] [Fintype G], Nat.card G = n →
      ¬ Group.IsNilpotent G →
        5 * 2 ^ (Arxiv.«2604.08040».numPrimeFactors G - 2) ≤ Arxiv.«2604.08040».cyc G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard hnotnil
    classical
    rw [numPrimeFactors_eq_natCard]
    set S := (Nat.card G).primeFactors
    have hS_ge2 : 2 ≤ S.card := by
      by_contra hlt
      push Not at hlt
      exact hnotnil (isNilpotent_of_primeFactors_card_le_one (by show S.card ≤ 1; omega))
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    set p := S.min' hS_ne
    have hp_mem : p ∈ S := Finset.min'_mem S hS_ne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_min : ∀ q ∈ S, p ≤ q := fun q hq => Finset.min'_le S q hq
    obtain ⟨x, hx, P, hP_le⟩ := exists_prime_order_comm_sylow hp hp_dvd
    set X := Subgroup.zpowers x
    set H := Subgroup.centralizer (X : Set G)
    set N := sNorm X
    have hX_card : Nat.card X = p := by rw [Nat.card_zpowers, hx]
    by_cases hH_top : H = ⊤
    · have hxz : x ∈ Subgroup.center G := by
        rw [Subgroup.mem_center_iff]
        intro g
        have hg : g ∈ H := by rw [hH_top]; trivial
        exact (hg x (Subgroup.mem_zpowers x)).symm
      have : X.Normal := by
        constructor
        intro y hy g
        rcases hy with ⟨k, rfl⟩
        have hc : Commute g (x ^ k) := Commute.zpow_right (Subgroup.mem_center_iff.mp hxz g) k
        rw [hc.eq, mul_inv_cancel_right]; exact ⟨k, rfl⟩
      have hquot_notnil : ¬ Group.IsNilpotent (G ⧸ X) := by
        intro hqnil
        have hker_le : (QuotientGroup.mk' X).ker ≤ Subgroup.center G := by
          rw [QuotientGroup.ker_mk', Subgroup.zpowers_le]; exact hxz
        exact hnotnil (Subgroup.isNilpotent_of_ker_le_center (QuotientGroup.mk' X) hker_le)
      have hquot_lt : Nat.card (G ⧸ X) < n := by
        have hmul : p * Nat.card (G ⧸ X) = n := by
          rw [← hcard, ← hX_card, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
        have hpos : 0 < Nat.card (G ⧸ X) := Nat.card_pos
        have hp_gt : 1 < p := hp.one_lt
        nlinarith
      by_cases hp_quot : p ∣ Nat.card (G ⧸ X)
      · have hpf_eq : (Nat.card (G ⧸ X)).primeFactors = S := by
          have hmul : p * Nat.card (G ⧸ X) = Nat.card G := by
            rw [← hX_card, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
          rw [show S = (Nat.card G).primeFactors from rfl, ← hmul,
              Nat.primeFactors_mul hp.ne_zero (Nat.card_pos (α := G ⧸ X)).ne']
          ext q
          simp only [Finset.mem_union, hp.primeFactors, Finset.mem_singleton]
          exact ⟨fun h => Or.inr h, fun h => h.elim (fun heq => by
            subst heq; exact Nat.mem_primeFactors.mpr ⟨hp, hp_quot, (Nat.card_pos (α := G ⧸ X)).ne'⟩) id⟩
        have hIH := ih (Nat.card (G ⧸ X)) hquot_lt (G ⧸ X) rfl hquot_notnil
        rw [numPrimeFactors_eq_natCard, hpf_eq] at hIH
        rw [cyc_eq_cycPi_univ] at hIH ⊢
        exact le_trans hIH (cycPi_quotient_le X (fun _ _ _ => trivial))
      · have hpf_eq : (Nat.card (G ⧸ X)).primeFactors = S.erase p := by
          have hmul : p * Nat.card (G ⧸ X) = Nat.card G := by
            rw [← hX_card, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
          ext q
          simp only [S, Finset.mem_erase, Nat.mem_primeFactors]
          constructor
          · rintro ⟨hq, hqd, _⟩
            exact ⟨fun hqp => hp_quot (hqp ▸ hqd), hq,
              dvd_trans hqd (by rw [← hmul]; exact dvd_mul_left _ _), (Nat.card_pos (α := G)).ne'⟩
          · rintro ⟨hqne, hq, hqd, _⟩
            rw [← hmul] at hqd
            exact ⟨hq, (hq.dvd_mul.mp hqd).resolve_left (fun h => hqne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)),
              (Nat.card_pos (α := G ⧸ X)).ne'⟩
        have hquot_ge2 : 2 ≤ (Nat.card (G ⧸ X)).primeFactors.card := by
          by_contra hlt; push Not at hlt
          exact hquot_notnil (isNilpotent_of_primeFactors_card_le_one (by omega))
        have hIH := ih (Nat.card (G ⧸ X)) hquot_lt (G ⧸ X) rfl hquot_notnil
        rw [numPrimeFactors_eq_natCard, hpf_eq, Finset.card_erase_of_mem hp_mem] at hIH
        rw [hpf_eq, Finset.card_erase_of_mem hp_mem] at hquot_ge2
        rw [cyc_eq_cycPi_univ] at hIH ⊢
        have hdouble := two_mul_cycPi_quotient_le_of_central_prime (PSet := Set.univ) hp hx hxz trivial hp_quot
        calc 5 * 2 ^ (S.card - 2)
            = 2 * (5 * 2 ^ (S.card - 1 - 2)) := by
              have hexp : S.card - 2 = (S.card - 1 - 2) + 1 := by omega
              rw [hexp, pow_succ']; ring
          _ ≤ 2 * cycPi (G ⧸ X) Set.univ := Nat.mul_le_mul_left 2 hIH
          _ ≤ cycPi G Set.univ := hdouble
    · have hH_le_N : H ≤ N := Subgroup.centralizer_le_normalizer (X : Set G)
      have hNH_eq1 : (H.subgroupOf N).index = 1 := by
        have h1 : (H.subgroupOf N).index ∣ p - 1 := index_centralizer_in_normalizer_dvd_pred hp hx
        have h2 : (H.subgroupOf N).index ∣ Nat.card G :=
          dvd_trans (Subgroup.index_dvd_card (H.subgroupOf N)) (Subgroup.card_subgroup_dvd_card N)
        by_contra hne1
        obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
        have hq_mem : q ∈ S := Nat.mem_primeFactors.mpr ⟨hq, dvd_trans hqd h2, (Nat.card_pos (α := G)).ne'⟩
        have hq_ge : p ≤ q := hp_min q hq_mem
        have hq_le : q ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) (dvd_trans hqd h1)
        have := hp.two_le
        omega
      have hHN : H = N := by
        have htop : H.subgroupOf N = ⊤ := Subgroup.index_eq_one.mp hNH_eq1
        apply le_antisymm hH_le_N
        intro g hg
        have : (⟨g, hg⟩ : N) ∈ H.subgroupOf N := by rw [htop]; trivial
        exact this
      set k := N.index
      have hk_ne1 : k ≠ 1 := fun h => hH_top (hHN.trans (Subgroup.index_eq_one.mp h))
      have hk_pos : 0 < k := Subgroup.index_ne_zero_of_finite.bot_lt
      have hp_ndvd_k : ¬ p ∣ k := by
        intro hpk
        have : Fact p.Prime := ⟨hp⟩
        have hP_card : Nat.card P = p ^ (Nat.card G).factorization p := P.card_eq_multiplicity
        have hP_dvd_H : Nat.card P ∣ Nat.card H := Subgroup.card_dvd_of_le hP_le
        have hmul : Nat.card N * k = Nat.card G := N.card_mul_index
        rw [← hHN] at hmul
        have hd1 : p ^ (Nat.card G).factorization p * p ∣ Nat.card G := by
          have := mul_dvd_mul (hP_card ▸ hP_dvd_H) hpk
          rwa [hmul] at this
        have hfac_G : (Nat.card G).factorization p + 1 ≤ (Nat.card G).factorization p :=
          (hp.pow_dvd_iff_le_factorization (Nat.card_pos (α := G)).ne').mp (by rw [pow_succ]; exact hd1)
        omega
      have hk_prime_ge3 : ∀ q, q.Prime → q ∣ k → 3 ≤ q := by
        intro q hq hqk
        have hq_dvd_G : q ∣ Nat.card G := dvd_trans hqk (Subgroup.index_dvd_card N)
        have hq_ge : p ≤ q := hp_min q (Nat.mem_primeFactors.mpr ⟨hq, hq_dvd_G, (Nat.card_pos (α := G)).ne'⟩)
        have hq_ne : q ≠ p := fun h => hp_ndvd_k (h ▸ hqk)
        have := hp.two_le; omega
      have hk_ge3 : 3 ≤ k := by
        obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk_ne1
        exact le_trans (hk_prime_ge3 q hq hqk) (Nat.le_of_dvd hk_pos hqk)
      set S1 := S.filter (fun q => q ∣ Nat.card H)
      set T := S.filter (fun q => ¬ q ∣ Nat.card H)
      have hcard_split : S.card = S1.card + T.card :=
        (Finset.card_filter_add_card_filter_not (fun q => q ∣ Nat.card H)).symm
      have hp_dvd_H : p ∣ Nat.card H := by
        have hX_le : X ≤ H := fun y hy z hz => by
          rcases hy with ⟨a, rfl⟩; rcases hz with ⟨b, rfl⟩
          exact ((Commute.refl x).zpow_left b).zpow_right a
        have := Subgroup.card_dvd_of_le hX_le
        rwa [hX_card] at this
      have hp_S1 : p ∈ S1 := Finset.mem_filter.mpr ⟨hp_mem, hp_dvd_H⟩
      have hS1_pos : 1 ≤ S1.card := Finset.card_pos.mpr ⟨p, hp_S1⟩
      let PSet' : Set ℕ := {q | q ≠ p}
      have hp_not : p ∉ PSet' := fun h => h rfl
      have hH_pf : (Nat.card H).primeFactors.filter (· ∈ PSet') = S1.erase p := by
        ext q
        simp only [S1, S, PSet', Finset.mem_erase, Finset.mem_filter, Nat.mem_primeFactors,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hq, hqd, _⟩, hqne⟩
          exact ⟨hqne, ⟨hq, dvd_trans hqd (Subgroup.card_subgroup_dvd_card H),
            (Nat.card_pos (α := G)).ne'⟩, hqd⟩
        · rintro ⟨hqne, ⟨hq, _, _⟩, hqd⟩
          exact ⟨⟨hq, hqd, (Nat.card_pos (α := H)).ne'⟩, hqne⟩
      have hIH_H := two_pow_le_cycPi (Nat.card H) H rfl PSet'
      rw [hH_pf, Finset.card_erase_of_mem hp_S1] at hIH_H
      have hcount := (card_conj_zpowers_mul_cycPi hp hx PSet' hp_not).2
      have hT_dvd_k : ∀ q ∈ T, q.Prime ∧ 3 ≤ q ∧ q ∣ k := by
        intro q hq
        have hqS := (Finset.mem_filter.mp hq).1
        have hq_ndH := (Finset.mem_filter.mp hq).2
        have hq_prime := Nat.prime_of_mem_primeFactors hqS
        have hq_dvd_G := Nat.dvd_of_mem_primeFactors hqS
        have hmul : Nat.card H * k = Nat.card G := by rw [hHN]; exact N.card_mul_index
        rw [← hmul] at hq_dvd_G
        have hqk := (hq_prime.dvd_mul.mp hq_dvd_G).resolve_left hq_ndH
        exact ⟨hq_prime, hk_prime_ge3 q hq_prime hqk, hqk⟩
      by_cases hT0 : T.card = 0
      · have hS1_eq : S1.card = S.card := by omega
        have hsub : Nat.card {C : Subgroup G // IsCyclic C ∧ IsPiSubgroup (insert p PSet') C ∧
            ∀ q, q.Prime → q ∣ Nat.card C → q ∣ Nat.card H} ≤ Arxiv.«2604.08040».cyc G := by
          unfold Arxiv.«2604.08040».cyc
          exact Nat.card_le_card_of_injective (fun ⟨C, h1, _, _⟩ => ⟨C, h1⟩)
            (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ heq => by simpa using heq)
        calc 5 * 2 ^ (S.card - 2)
            ≤ 8 * 2 ^ (S.card - 2) := Nat.mul_le_mul_right _ (by decide)
          _ = 4 * 2 ^ (S1.card - 1) := by
              have hexp : S1.card - 1 = (S.card - 2) + 1 := by omega
              rw [hexp, pow_succ']; ring
          _ ≤ (k + 1) * 2 ^ (S1.card - 1) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (k + 1) * cycPi H PSet' := Nat.mul_le_mul_left _ hIH_H
          _ ≤ Arxiv.«2604.08040».cyc G := le_trans hcount hsub
      · by_cases hT1 : T.card = 1
        · have hS1_eq : S1.card - 1 = S.card - 2 := by omega
          by_cases hk4 : 4 ≤ k
          · have hsub : Nat.card {C : Subgroup G // IsCyclic C ∧ IsPiSubgroup (insert p PSet') C ∧
                ∀ q, q.Prime → q ∣ Nat.card C → q ∣ Nat.card H} ≤ Arxiv.«2604.08040».cyc G := by
              unfold Arxiv.«2604.08040».cyc
              exact Nat.card_le_card_of_injective (fun ⟨C, h1, _, _⟩ => ⟨C, h1⟩)
                (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ heq => by simpa using heq)
            calc 5 * 2 ^ (S.card - 2)
                = 5 * 2 ^ (S1.card - 1) := by rw [hS1_eq]
              _ ≤ (k + 1) * 2 ^ (S1.card - 1) := Nat.mul_le_mul_right _ (by omega)
              _ ≤ (k + 1) * cycPi H PSet' := Nat.mul_le_mul_left _ hIH_H
              _ ≤ Arxiv.«2604.08040».cyc G := le_trans hcount hsub
          · have hk3 : k = 3 := by omega
            obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hT1
            have hr_mem : r ∈ T := by rw [hr_eq]; exact Finset.mem_singleton_self r
            obtain ⟨_, _, hr_dvd_k⟩ := hT_dvd_k r hr_mem
            have hr3 : r = 3 := by
              rw [hk3] at hr_dvd_k
              have hr_ge3 : 3 ≤ r := (hT_dvd_k r hr_mem).2.1
              have := Nat.le_of_dvd (by decide) hr_dvd_k
              omega
            subst hr3
            have hp2 : p = 2 := by
              have h3S : 3 ∈ S := (Finset.mem_filter.mp hr_mem).1
              have h1 : p ≤ 3 := hp_min 3 h3S
              have h2 : p ≠ 3 := fun h => hp_ndvd_k (h ▸ hr_dvd_k)
              have h3 := hp.two_le
              omega
            have h3_dvd_G : 3 ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr_mem).1
            have : Fact (Nat.Prime 3) := ⟨by decide⟩
            obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_natCard 3 h3_dvd_G
            have hM := card_cyc_div_prime_ge (r := 3) (by decide) hy ⊤ le_top
              (fun q _ _ hd => by simp at hd; omega)
            rw [Subgroup.index_top, one_mul] at hM
            have hfilter3 : S.filter (fun q => 3 < q) = (S.erase 2).erase 3 := by
              ext q
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · intro ⟨hqS, hq3⟩; exact ⟨by omega, by omega, hqS⟩
              · intro ⟨hq3, hq2, hqS⟩
                have hqp := (Nat.prime_of_mem_primeFactors hqS).two_le
                exact ⟨hqS, by omega⟩
            have h3_mem_erase : 3 ∈ S.erase 2 :=
              Finset.mem_erase.mpr ⟨by decide, (Finset.mem_filter.mp hr_mem).1⟩
            have h2_mem_S : 2 ∈ S := hp2 ▸ hp_mem
            have hcard_gt3 : (S.filter (fun q => 3 < q)).card = S.card - 2 := by
              rw [hfilter3, Finset.card_erase_of_mem h3_mem_erase, Finset.card_erase_of_mem h2_mem_S]
              omega
            rw [hcard_gt3] at hM
            have h3_ndvd_H : ¬ 3 ∣ Nat.card H := (Finset.mem_filter.mp hr_mem).2
            let A := {C : Subgroup G // IsCyclic C ∧ IsPiSubgroup (insert p PSet') C ∧
              ∀ q, q.Prime → q ∣ Nat.card C → q ∣ Nat.card H}
            let B := {C : Subgroup G // IsCyclic C ∧ 3 ∣ Nat.card C}
            have hdisj : Nat.card A + Nat.card B ≤ Arxiv.«2604.08040».cyc G := by
              unfold Arxiv.«2604.08040».cyc
              let incl : A ⊕ B → {C : Subgroup G // IsCyclic C} := fun z =>
                match z with
                | Sum.inl ⟨C, h1, _, _⟩ => ⟨C, h1⟩
                | Sum.inr ⟨C, h1, _⟩ => ⟨C, h1⟩
              have hinj : Function.Injective incl := by
                rintro (⟨C₁, _, _, hH₁⟩ | ⟨C₁, _, h3₁⟩) (⟨C₂, _, _, hH₂⟩ | ⟨C₂, _, h3₂⟩) heq
                · simp only [incl, Subtype.mk.injEq] at heq; subst heq; rfl
                · simp only [incl, Subtype.mk.injEq] at heq; subst heq
                  exact absurd (hH₁ 3 (by decide) h3₂) h3_ndvd_H
                · simp only [incl, Subtype.mk.injEq] at heq; subst heq
                  exact absurd (hH₂ 3 (by decide) h3₁) h3_ndvd_H
                · simp only [incl, Subtype.mk.injEq] at heq; subst heq; rfl
              have := Nat.card_le_card_of_injective incl hinj
              rwa [Nat.card_sum] at this
            have hA_ge : 4 * 2 ^ (S.card - 2) ≤ Nat.card A := by
              calc 4 * 2 ^ (S.card - 2)
                  = (k + 1) * 2 ^ (S1.card - 1) := by rw [hk3, hS1_eq]
                _ ≤ (k + 1) * cycPi H PSet' := Nat.mul_le_mul_left _ hIH_H
                _ ≤ Nat.card A := hcount
            calc 5 * 2 ^ (S.card - 2)
                = 4 * 2 ^ (S.card - 2) + 2 ^ (S.card - 2) := by ring
              _ ≤ Nat.card A + Nat.card B := Nat.add_le_add hA_ge hM
              _ ≤ Arxiv.«2604.08040».cyc G := hdisj
        · have hT_ge2 : 2 ≤ T.card := by omega
          have hprod_dvd : (∏ q ∈ T, q) ∣ k :=
            prod_primes_dvd_of_forall_dvd fun q hq => ⟨(hT_dvd_k q hq).1, (hT_dvd_k q hq).2.2⟩
          have hk_ge : 3 ^ T.card ≤ k :=
            le_trans (pow_le_prod_of_forall_le fun q hq => (hT_dvd_k q hq).2.1)
              (Nat.le_of_dvd hk_pos hprod_dvd)
          have h5pow : 5 * 2 ^ (T.card - 1) ≤ k + 1 :=
            le_trans (five_mul_two_pow_le_three_pow_add_one hT_ge2) (by omega)
          have hsub : Nat.card {C : Subgroup G // IsCyclic C ∧ IsPiSubgroup (insert p PSet') C ∧
              ∀ q, q.Prime → q ∣ Nat.card C → q ∣ Nat.card H} ≤ Arxiv.«2604.08040».cyc G := by
            unfold Arxiv.«2604.08040».cyc
            exact Nat.card_le_card_of_injective (fun ⟨C, h1, _, _⟩ => ⟨C, h1⟩)
              (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ heq => by simpa using heq)
          calc 5 * 2 ^ (S.card - 2)
              = (5 * 2 ^ (T.card - 1)) * 2 ^ (S1.card - 1) := by
                rw [mul_assoc, ← pow_add]; congr 2; omega
            _ ≤ (k + 1) * 2 ^ (S1.card - 1) := Nat.mul_le_mul_right _ h5pow
            _ ≤ (k + 1) * cycPi H PSet' := Nat.mul_le_mul_left _ hIH_H
            _ ≤ Arxiv.«2604.08040».cyc G := le_trans hcount hsub

/- ### Part 7: Helpers for Theorem 4.2 (`solvable_of_cyc_lt_two_pow_succ`) -/

lemma isSolvable_of_card_dvd_prime_pow {G : Type*} [Group G] [Finite G]
    {p k : ℕ} (hp : p.Prime) (hdvd : Nat.card G ∣ p ^ k) : Group.IsSolvable G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have : Group.IsNilpotent G := (IsPGroup.of_card hm).isNilpotent
  infer_instance

lemma isSolvable_of_card_dvd_six {G : Type*} [Group G] [Finite G]
    (hdvd : Nat.card G ∣ 6) : Group.IsSolvable G := by
  have hle : Nat.card G ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < Nat.card G := Nat.card_pos
  by_cases h6 : Nat.card G = 6
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let R : Sylow 3 G := Classical.arbitrary (Sylow 3 G)
    have hfac6 : (6 : ℕ).factorization 3 = 1 := by
      have h1 : 1 ≤ (6 : ℕ).factorization 3 :=
        ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by decide)).mp (by decide)
      have h2 : ¬ 2 ≤ (6 : ℕ).factorization 3 := fun h => by
        have := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by decide)).mpr h
        norm_num at this
      omega
    have hR_card : Nat.card R = 3 := by
      rw [R.card_eq_multiplicity, h6, hfac6, pow_one]
    have hR_idx : (R : Subgroup G).index = 2 := by
      have hmul := (R : Subgroup G).card_mul_index
      rw [hR_card, h6] at hmul; omega
    have : (R : Subgroup G).Normal := Subgroup.normal_of_index_eq_two hR_idx
    have : Group.IsSolvable R :=
      isSolvable_of_card_dvd_prime_pow (p := 3) (k := 1) (by decide) (by rw [hR_card]; simp)
    have : Group.IsSolvable (G ⧸ (R : Subgroup G)) :=
      isSolvable_of_card_dvd_prime_pow (p := 2) (k := 1) (by decide)
        (by rw [← Subgroup.index_eq_card, hR_idx]; simp)
    exact Group.isSolvable_of_ker_le_range (R : Subgroup G).subtype (QuotientGroup.mk' (R : Subgroup G))
      (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
  · interval_cases hcard : Nat.card G
    · exact isSolvable_of_card_dvd_prime_pow (p := 2) (k := 0) (by decide) (by rw [hcard]; simp)
    · exact isSolvable_of_card_dvd_prime_pow (p := 2) (k := 1) (by decide) (by rw [hcard]; simp)
    · exact isSolvable_of_card_dvd_prime_pow (p := 3) (k := 1) (by decide) (by rw [hcard]; simp)
    · norm_num [hcard] at hdvd
    · norm_num [hcard] at hdvd
    · exact absurd rfl h6

lemma centralizer_eq_zpowers_of_orderOf_five {α : Type*} [Fintype α]
    (hα : Fintype.card α = 5) {σ : Equiv.Perm α} (hσ : orderOf σ = 5) :
    Subgroup.centralizer (Subgroup.zpowers σ : Set (Equiv.Perm α)) = Subgroup.zpowers σ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply le_antisymm
  · intro ρ hρ
    have hcomm : ρ * σ = σ * ρ := (hρ σ (Subgroup.mem_zpowers σ)).symm
    have hne1 : σ ≠ 1 := fun h => by rw [h, orderOf_one] at hσ; omega
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : α, σ a₀ ≠ a₀ := by
      by_contra hall; push Not at hall
      exact hne1 (Equiv.ext hall)
    have horb : ∀ a : α, ∃ k : ℕ, (σ ^ k) a₀ = a := by
      let f : Fin 5 → α := fun k => (σ ^ k.val) a₀
      have hfinj : Function.Injective f := by
        intro i j hij
        by_contra hne
        have hlt_or : i.val < j.val ∨ j.val < i.val := by
          have : i.val ≠ j.val := fun h => hne (Fin.ext h)
          omega
        have hstep : ∀ (i j : Fin 5), f i = f j → i.val < j.val → False := by
          intro i j hij hlt
          set d := j.val - i.val
          have hd_pos : 0 < d := by omega
          have hd_lt : d < 5 := by omega
          have hfix : (σ ^ d) a₀ = a₀ := by
            have : (σ ^ i.val) ((σ ^ d) a₀) = (σ ^ i.val) a₀ := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
              exact hij.symm
            exact (σ ^ i.val).injective this
          obtain ⟨u, v, huv⟩ : ∃ u v : ℕ, d * u = 5 * v + 1 := by
            have h1 : ∃ u : ℕ, (d * u) % 5 = 1 := by
              have hne0 : (d : ZMod 5) ≠ 0 := by
                intro h0
                have : 5 ∣ d := (ZMod.natCast_eq_zero_iff d 5).mp h0
                have := Nat.le_of_dvd hd_pos this; omega
              have hinv : (d : ZMod 5) * (d : ZMod 5)⁻¹ = 1 := mul_inv_cancel₀ hne0
              refine ⟨((d : ZMod 5)⁻¹).val, ?_⟩
              have hcast : ((d * ((d : ZMod 5)⁻¹).val : ℕ) : ZMod 5) = (1 : ZMod 5) := by
                push_cast; rw [ZMod.natCast_zmod_val, hinv]
              have hval := congrArg ZMod.val hcast
              rw [ZMod.val_natCast, ZMod.val_one] at hval
              exact hval
            obtain ⟨u, hu⟩ := h1
            exact ⟨u, (d * u) / 5, by omega⟩
          have hfix1 : σ a₀ = a₀ := by
            have hpow_fix : ∀ n : ℕ, ((σ ^ d) ^ n) a₀ = a₀ := by
              intro n; induction n with
              | zero => rfl
              | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
            have h1 := hpow_fix u
            rw [← pow_mul, huv, pow_succ, pow_mul, ← hσ, pow_orderOf_eq_one, one_pow, one_mul] at h1
            exact h1
          exact ha₀ hfix1
        rcases hlt_or with hlt | hgt
        · exact hstep i j hij hlt
        · exact hstep j i hij.symm hgt
      have hsurj : Function.Surjective f :=
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [hα]⟩).2
      intro a
      obtain ⟨k, hk⟩ := hsurj a
      exact ⟨k.val, hk⟩
    obtain ⟨m, hm⟩ := horb (ρ a₀)
    refine ⟨(m : ℤ), ?_⟩
    change σ ^ (m : ℤ) = ρ
    rw [zpow_natCast]
    ext a
    obtain ⟨k, rfl⟩ := horb a
    have hcomm_k : ρ * σ ^ k = σ ^ k * ρ := (Commute.pow_right hcomm k).eq
    have hcomm_km : σ ^ k * σ ^ m = σ ^ m * σ ^ k := by rw [← pow_add, add_comm, pow_add]
    calc (σ ^ m) ((σ ^ k) a₀) = (σ ^ m * σ ^ k) a₀ := rfl
      _ = (σ ^ k * σ ^ m) a₀ := by rw [hcomm_km]
      _ = (σ ^ k) ((σ ^ m) a₀) := rfl
      _ = (σ ^ k) (ρ a₀) := by rw [hm]
      _ = (σ ^ k * ρ) a₀ := rfl
      _ = (ρ * σ ^ k) a₀ := by rw [hcomm_k]
      _ = ρ ((σ ^ k) a₀) := rfl
  · intro g hg y hy
    rcases hg with ⟨k, rfl⟩; rcases hy with ⟨l, rfl⟩
    exact ((Commute.refl σ).zpow_left l).zpow_right k

lemma perm_five_subgroup_dichotomy {α : Type*} [Fintype α] (hα : Fintype.card α = 5)
    (Q : Subgroup (Equiv.Perm α)) (h5 : 5 ∣ Nat.card Q) :
    (Group.IsSolvable Q ∧ Nat.card Q ∣ 20) ∨
    (∀ Ybar : Subgroup Q, Nat.card Ybar = 5 → (sNorm Ybar).index = 6) := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hS5_card : Nat.card (Equiv.Perm α) = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, hα]; decide
  have hQ_dvd120 : Nat.card Q ∣ 120 := hS5_card ▸ Subgroup.card_subgroup_dvd_card Q
  have hY_norm_dvd20 : ∀ Ybar : Subgroup Q, Nat.card Ybar = 5 → Nat.card (sNorm Ybar) ∣ 20 := by
    intro Ybar hY5
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_natCard (G := Ybar) 5 (by rw [hY5])
    have hg_ord : orderOf (g : Q) = 5 := by rw [Subgroup.orderOf_coe]; exact hg
    have hY_eq : Ybar = Subgroup.zpowers (g : Q) := by
      apply (Subgroup.eq_of_le_of_card_ge _ _).symm
      · rw [Subgroup.zpowers_le]; exact g.2
      · rw [Nat.card_zpowers, hg_ord, hY5]
    have hσ_ord : orderOf ((g : Q) : Equiv.Perm α) = 5 := by rw [Subgroup.orderOf_coe]; exact hg_ord
    have hcent_eq : Subgroup.centralizer (Ybar : Set Q) = Ybar := by
      apply le_antisymm
      · intro q hq
        have hq' : (q : Equiv.Perm α) ∈
            Subgroup.centralizer (Subgroup.zpowers ((g : Q) : Equiv.Perm α) : Set (Equiv.Perm α)) := by
          intro y hy
          rcases hy with ⟨k, rfl⟩
          have hk : (g : Q) ^ k ∈ Ybar := Ybar.zpow_mem g.2 k
          have := congrArg Subtype.val (hq ((g : Q) ^ k) hk)
          simpa using this
        rw [centralizer_eq_zpowers_of_orderOf_five hα hσ_ord] at hq'
        rcases hq' with ⟨k, hk⟩
        rw [hY_eq]
        exact ⟨k, Subtype.ext hk⟩
      · intro q hq y hy
        rw [hY_eq] at hq hy
        rcases hq with ⟨k, rfl⟩; rcases hy with ⟨l, rfl⟩
        exact ((Commute.refl (g : Q)).zpow_left l).zpow_right k
    have hidx_dvd4 : (Ybar.subgroupOf (sNorm Ybar)).index ∣ 4 := by
      have := index_centralizer_in_normalizer_dvd_pred (by decide : Nat.Prime 5) hg_ord
      rw [← hY_eq, hcent_eq] at this
      exact this
    have hmul : Nat.card Ybar * (Ybar.subgroupOf (sNorm Ybar)).index = Nat.card (sNorm Ybar) := by
      have h1 := (Ybar.subgroupOf (sNorm Ybar)).card_mul_index
      have heq : Nat.card (Ybar.subgroupOf (sNorm Ybar)) = Nat.card Ybar := by
        apply Nat.card_congr
        exact
          { toFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
            invFun := fun ⟨z, hz⟩ => ⟨⟨z, Subgroup.le_normalizer hz⟩, hz⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      rwa [heq] at h1
    rw [← hmul, hY5]
    exact mul_dvd_mul_left 5 hidx_dvd4
  let P5 : Sylow 5 Q := Classical.arbitrary (Sylow 5 Q)
  have h120_fac5 : (120 : ℕ).factorization 5 = 1 := by
    have h1 : 1 ≤ (120 : ℕ).factorization 5 :=
      (Nat.prime_five.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
    have h2 : ¬ 2 ≤ (120 : ℕ).factorization 5 := fun h => by
      have := (Nat.prime_five.pow_dvd_iff_le_factorization (by decide)).mpr h
      norm_num at this
    omega
  have hP5_card : Nat.card P5 = 5 := by
    rw [P5.card_eq_multiplicity]
    have hfac1 : 1 ≤ (Nat.card Q).factorization 5 :=
      (Nat.prime_five.dvd_iff_one_le_factorization (Nat.card_pos (α := Q)).ne').mp h5
    have hfac_le : (Nat.card Q).factorization 5 ≤ (120 : ℕ).factorization 5 :=
      (Nat.factorization_le_iff_dvd (Nat.card_pos (α := Q)).ne' (by decide)).mpr hQ_dvd120 5
    have : (Nat.card Q).factorization 5 = 1 := by omega
    rw [this, pow_one]
  have hnorm_idx_dvd24 : (sNorm (P5 : Subgroup Q)).index ∣ 24 := by
    have hmul : 5 * (sNorm (P5 : Subgroup Q)).index ∣ 120 := by
      have h1 : Nat.card (sNorm (P5 : Subgroup Q)) * (sNorm (P5 : Subgroup Q)).index =
          Nat.card Q := (sNorm (P5 : Subgroup Q)).card_mul_index
      have h5n : 5 ∣ Nat.card (sNorm (P5 : Subgroup Q)) := by
        have hd : Nat.card (P5 : Subgroup Q) ∣ Nat.card (sNorm (P5 : Subgroup Q)) :=
          Subgroup.card_dvd_of_le Subgroup.le_normalizer
        rwa [hP5_card] at hd
      exact dvd_trans (mul_dvd_mul_right h5n _) (h1.symm ▸ hQ_dvd120)
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)).mp hmul
  have hsylow_card : Nat.card (Sylow 5 Q) = (sNorm (P5 : Subgroup Q)).index :=
    Sylow.card_eq_index_normalizer P5
  have hmod1 : (sNorm (P5 : Subgroup Q)).index ≡ 1 [MOD 5] := by
    rw [← hsylow_card]; exact card_sylow_modEq_one 5 Q
  have hidx_cases : (sNorm (P5 : Subgroup Q)).index = 1 ∨
      (sNorm (P5 : Subgroup Q)).index = 6 := by
    have hle : (sNorm (P5 : Subgroup Q)).index ≤ 24 := Nat.le_of_dvd (by decide) hnorm_idx_dvd24
    have hmod : (sNorm (P5 : Subgroup Q)).index % 5 = 1 := hmod1
    have haux : ∀ m ≤ 24, m ∣ 24 → m % 5 = 1 → m = 1 ∨ m = 6 := by decide
    exact haux _ hle hnorm_idx_dvd24 hmod
  rcases hidx_cases with h1 | h6
  · left
    have htop : sNorm (P5 : Subgroup Q) = ⊤ := Subgroup.index_eq_one.mp h1
    have hQ20 : Nat.card Q ∣ 20 := by
      have := hY_norm_dvd20 P5 hP5_card
      rwa [htop, Subgroup.card_top] at this
    have : (P5 : Subgroup Q).Normal := Subgroup.normalizer_eq_top_iff.mp htop
    have : Group.IsSolvable P5 :=
      isSolvable_of_card_dvd_prime_pow (p := 5) (k := 1) (by decide) (by rw [hP5_card]; simp)
    have hquot_dvd4 : Nat.card (Q ⧸ (P5 : Subgroup Q)) ∣ 4 := by
      have hmul : 5 * Nat.card (Q ⧸ (P5 : Subgroup Q)) = Nat.card Q := by
        have h0 := (P5 : Subgroup Q).card_mul_index
        rw [hP5_card, Subgroup.index_eq_card] at h0
        exact h0
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)).mp (hmul.symm ▸ hQ20)
    have : Group.IsSolvable (Q ⧸ (P5 : Subgroup Q)) :=
      isSolvable_of_card_dvd_prime_pow (p := 2) (k := 2) (by decide) hquot_dvd4
    exact ⟨Group.isSolvable_of_ker_le_range (P5 : Subgroup Q).subtype (QuotientGroup.mk' (P5 : Subgroup Q))
      (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]), hQ20⟩
  · right
    intro Ybar hY5
    have hY_pg : IsPGroup 5 Ybar := IsPGroup.of_card (n := 1) (by rw [hY5, pow_one])
    obtain ⟨S5, hYS⟩ := hY_pg.exists_le_sylow
    have hS5_card : Nat.card S5 = 5 := by
      rw [S5.card_eq_multiplicity, ← P5.card_eq_multiplicity, hP5_card]
    have hY_eq : Ybar = (S5 : Subgroup Q) :=
      Subgroup.eq_of_le_of_card_ge hYS (by rw [hS5_card, hY5])
    have hS5_idx : Nat.card (Sylow 5 Q) = (sNorm (S5 : Subgroup Q)).index :=
      Sylow.card_eq_index_normalizer S5
    rw [hY_eq, ← hS5_idx, hsylow_card, h6]

lemma cyc_ge_of_two_central_prime_subgroups {K : Type*} [Group K] [Fintype K]
    {x₁ x₂ : K} {p : ℕ} (hp : p.Prime)
    (hx₁ : orderOf x₁ = p) (hx₂ : orderOf x₂ = p)
    (hz₁ : x₁ ∈ Subgroup.center K) (hz₂ : x₂ ∈ Subgroup.center K)
    (hne : Subgroup.zpowers x₁ ≠ Subgroup.zpowers x₂)
    [(Subgroup.zpowers x₁ ⊔ Subgroup.zpowers x₂).Normal] :
    let V := Subgroup.zpowers x₁ ⊔ Subgroup.zpowers x₂
    Nat.card V = p ^ 2 ∧ Group.IsSolvable V ∧
    2 * Arxiv.«2604.08040».cyc (K ⧸ V) ≤ Arxiv.«2604.08040».cyc K ∧
    (¬ p ∣ Nat.card (K ⧸ V) → 4 * Arxiv.«2604.08040».cyc (K ⧸ V) ≤ Arxiv.«2604.08040».cyc K) := by
  classical
  set X₁ := Subgroup.zpowers x₁
  set X₂ := Subgroup.zpowers x₂
  set V := X₁ ⊔ X₂
  have : V.Normal := ‹_›
  have hV_le_Z : V ≤ Subgroup.center K :=
    sup_le (Subgroup.zpowers_le.mpr hz₁) (Subgroup.zpowers_le.mpr hz₂)
  have hX₁_card : Nat.card X₁ = p := by rw [Nat.card_zpowers, hx₁]
  have hX₂_card : Nat.card X₂ = p := by rw [Nat.card_zpowers, hx₂]
  have hinf_bot : X₁ ⊓ X₂ = ⊥ := by
    have hdvd : Nat.card (X₁ ⊓ X₂ : Subgroup K) ∣ p :=
      hX₁_card ▸ Subgroup.card_dvd_of_le inf_le_left
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · exfalso
      have h1 : X₁ ⊓ X₂ = X₁ := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hX₁_card, hp'])
      have h2 : X₁ ⊓ X₂ = X₂ := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hX₂_card, hp'])
      exact hne (h1.symm.trans h2)
  have hV_card : Nat.card V = p ^ 2 := by
    let φ : X₁ × X₂ →* V :=
      { toFun := fun ⟨a, b⟩ => ⟨a.1 * b.1, V.mul_mem (Subgroup.mem_sup_left a.2) (Subgroup.mem_sup_right b.2)⟩
        map_one' := by ext; simp
        map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
          ext
          have hc : b₁.1 * a₂.1 = a₂.1 * b₁.1 :=
            Subgroup.mem_center_iff.mp (hV_le_Z (Subgroup.mem_sup_left a₂.2)) b₁.1
          simp only [Subgroup.coe_mul]
          calc a₁.1 * a₂.1 * (b₁.1 * b₂.1) = a₁.1 * (a₂.1 * b₁.1) * b₂.1 := by group
            _ = a₁.1 * (b₁.1 * a₂.1) * b₂.1 := by rw [hc]
            _ = a₁.1 * b₁.1 * (a₂.1 * b₂.1) := by group }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_one]
      rintro ⟨a, b⟩ hab
      have h1 : a.1 * b.1 = 1 := congrArg Subtype.val hab
      have ha_eq : a.1 = b.1⁻¹ := eq_inv_of_mul_eq_one_left h1
      have ha_inf : a.1 ∈ X₁ ⊓ X₂ := ⟨a.2, ha_eq ▸ X₂.inv_mem b.2⟩
      rw [hinf_bot, Subgroup.mem_bot] at ha_inf
      have hb_one : b.1 = 1 := inv_eq_one.mp (ha_inf.symm.trans ha_eq).symm
      ext <;> [exact ha_inf; exact hb_one]
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨v, hv⟩
      have hle : V ≤ (φ.range).map V.subtype := by
        rw [sup_le_iff]
        constructor
        · intro a ha; exact ⟨⟨a, Subgroup.mem_sup_left ha⟩, ⟨(⟨a, ha⟩, 1), by ext; simp [φ]⟩, rfl⟩
        · intro b hb; exact ⟨⟨b, Subgroup.mem_sup_right hb⟩, ⟨(1, ⟨b, hb⟩), by ext; simp [φ]⟩, rfl⟩
      rcases hle hv with ⟨w, ⟨ab, hab⟩, hw⟩
      exact ⟨ab, Subtype.ext (by rw [hab]; exact hw)⟩
    have heq := Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm
    rw [heq, Nat.card_prod, hX₁_card, hX₂_card, sq]
  have hV_exp : ∀ v ∈ V, v ^ p = 1 := by
    intro v hv
    let E : Subgroup K :=
      { carrier := {w | w ∈ V ∧ w ^ p = 1}
        mul_mem' := fun {a b} ha hb => by
          refine ⟨V.mul_mem ha.1 hb.1, ?_⟩
          have hc : Commute a b := (Subgroup.mem_center_iff.mp (hV_le_Z ha.1) b).symm
          rw [hc.mul_pow, ha.2, hb.2, one_mul]
        one_mem' := ⟨V.one_mem, one_pow p⟩
        inv_mem' := fun {a} ha => ⟨V.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
    have hVE : V ≤ E := by
      rw [sup_le_iff]
      constructor
      · rintro _ ⟨k, rfl⟩
        refine ⟨Subgroup.mem_sup_left ⟨k, rfl⟩, ?_⟩
        change (x₁ ^ k) ^ p = 1
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hx₁, pow_orderOf_eq_one, one_zpow]
      · rintro _ ⟨k, rfl⟩
        refine ⟨Subgroup.mem_sup_right ⟨k, rfl⟩, ?_⟩
        change (x₂ ^ k) ^ p = 1
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hx₂, pow_orderOf_eq_one, one_zpow]
    exact (hVE hv).2
  have hV_solv : Group.IsSolvable V :=
    isSolvable_of_card_dvd_prime_pow (p := p) (k := 2) hp (by rw [hV_card])
  let π := QuotientGroup.mk' V
  have h2mul : 2 * Arxiv.«2604.08040».cyc (K ⧸ V) ≤ Arxiv.«2604.08040».cyc K := by
    have hlift2 : ∀ Cbar : {H : Subgroup (K ⧸ V) // IsCyclic H},
        ∃ C₁ C₂ : {H : Subgroup K // IsCyclic H},
          C₁.1.map π = Cbar.1 ∧ C₂.1.map π = Cbar.1 ∧ C₁ ≠ C₂ := by
      rintro ⟨Cbar, hcyc⟩
      obtain ⟨gbar, hgbar⟩ := hcyc.exists_generator
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective V gbar.1
      have hmap_g : (Subgroup.zpowers g).map π = Cbar := by
        ext z; simp only [Subgroup.mem_map, Subgroup.mem_zpowers_iff]
        constructor
        · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; rw [map_zpow, hg]; exact Cbar.zpow_mem gbar.2 k
        · intro hz; obtain ⟨k, hk⟩ := hgbar ⟨z, hz⟩
          exact ⟨g ^ k, ⟨k, rfl⟩, by rw [map_zpow, hg]; exact congrArg Subtype.val hk⟩
      have hinf_le_p : Nat.card (Subgroup.zpowers g ⊓ V : Subgroup K) ≤ p := by
        have hcyc_inf : IsCyclic (Subgroup.zpowers g ⊓ V : Subgroup K) :=
          isCyclic_of_injective (Subgroup.inclusion inf_le_left)
            (Subgroup.inclusion_injective inf_le_left)
        obtain ⟨u, hu⟩ := hcyc_inf.exists_generator
        have hup : u ^ p = 1 := Subtype.ext (hV_exp u.1 u.2.2)
        have hord_le : orderOf u ≤ p := Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hup)
        have htop : Subgroup.zpowers u = ⊤ := by ext z; simp [hu z]
        have hcard_eq : Nat.card (Subgroup.zpowers g ⊓ V : Subgroup K) = orderOf u := by
          rw [← Nat.card_zpowers, htop, Subgroup.card_top]
        omega
      have hex_v : ∃ v : K, v ∈ V ∧ v ∉ Subgroup.zpowers g := by
        by_contra hall; push Not at hall
        have hV_le : V ≤ Subgroup.zpowers g ⊓ V := fun v hv => ⟨hall v hv, hv⟩
        have hle := Subgroup.card_le_of_le hV_le
        rw [hV_card] at hle
        have : p < p ^ 2 := by nlinarith [hp.two_le]
        omega
      obtain ⟨v, hvV, hv_not⟩ := hex_v
      have hmap_gv : (Subgroup.zpowers (g * v)).map π = Cbar := by
        have hπgv : π (g * v) = π g := by
          have hπv : π v = 1 := (QuotientGroup.eq_one_iff v).mpr hvV
          rw [map_mul, hπv, mul_one]
        rw [MonoidHom.map_zpowers, hπgv, ← MonoidHom.map_zpowers, hmap_g]
      refine ⟨⟨Subgroup.zpowers g, inferInstance⟩, ⟨Subgroup.zpowers (g * v), inferInstance⟩,
        hmap_g, hmap_gv, fun heq => ?_⟩
      have hsub : Subgroup.zpowers g = Subgroup.zpowers (g * v) := congrArg Subtype.val heq
      have hgv : g * v ∈ Subgroup.zpowers g := hsub ▸ Subgroup.mem_zpowers (g * v)
      have hv_mem : v ∈ Subgroup.zpowers g := by
        have := (Subgroup.zpowers g).mul_mem ((Subgroup.zpowers g).inv_mem (Subgroup.mem_zpowers g)) hgv
        simpa using this
      exact hv_not hv_mem
    let f : Bool × {H : Subgroup (K ⧸ V) // IsCyclic H} → {H : Subgroup K // IsCyclic H} :=
      fun ⟨b, Cbar⟩ => if b then (hlift2 Cbar).choose else (hlift2 Cbar).choose_spec.choose
    have hf_inj : Function.Injective f := by
      rintro ⟨b₁, C₁⟩ ⟨b₂, C₂⟩ heq
      have hmap1 : (f (b₁, C₁)).1.map π = C₁.1 := by
        cases b₁
        · exact (hlift2 C₁).choose_spec.choose_spec.2.1
        · exact (hlift2 C₁).choose_spec.choose_spec.1
      have hmap2 : (f (b₂, C₂)).1.map π = C₂.1 := by
        cases b₂
        · exact (hlift2 C₂).choose_spec.choose_spec.2.1
        · exact (hlift2 C₂).choose_spec.choose_spec.1
      have hC : C₁ = C₂ := Subtype.ext (by rw [← hmap1, heq, hmap2])
      subst hC
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd heq.symm (hlift2 C₁).choose_spec.choose_spec.2.2
      · exact absurd heq (hlift2 C₁).choose_spec.choose_spec.2.2
      · rfl
    unfold Arxiv.«2604.08040».cyc
    have hle := Nat.card_le_card_of_injective f hf_inj
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hle
    exact hle
  have h4mul : ¬ p ∣ Nat.card (K ⧸ V) →
      4 * Arxiv.«2604.08040».cyc (K ⧸ V) ≤ Arxiv.«2604.08040».cyc K := by
    intro hndvd
    set X₃ := Subgroup.zpowers (x₁ * x₂)
    have hx₃_ne1 : x₁ * x₂ ≠ 1 := fun h => by
      have : x₁ = x₂⁻¹ := eq_inv_of_mul_eq_one_left h
      have hmem : x₁ ∈ X₁ ⊓ X₂ := ⟨Subgroup.mem_zpowers x₁, this ▸ X₂.inv_mem (Subgroup.mem_zpowers x₂)⟩
      rw [hinf_bot, Subgroup.mem_bot] at hmem
      rw [hmem, orderOf_one] at hx₁; exact hp.ne_one hx₁.symm
    have hx₃_ord : orderOf (x₁ * x₂) = p := by
      have hpow : (x₁ * x₂) ^ p = 1 :=
        hV_exp (x₁ * x₂) (V.mul_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers x₁))
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers x₂)))
      rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow) with h1 | hp'
      · exact absurd (orderOf_eq_one_iff.mp h1) hx₃_ne1
      · exact hp'
    have hne13 : X₁ ≠ X₃ := fun h => by
      have hmem : x₁ * x₂ ∈ X₁ := h ▸ Subgroup.mem_zpowers (x₁ * x₂)
      have hx₂_in : x₂ ∈ X₁ := by
        have := X₁.mul_mem (X₁.inv_mem (Subgroup.mem_zpowers x₁)) hmem
        simpa using this
      have : x₂ ∈ X₁ ⊓ X₂ := ⟨hx₂_in, Subgroup.mem_zpowers x₂⟩
      rw [hinf_bot, Subgroup.mem_bot] at this
      rw [this, orderOf_one] at hx₂; exact hp.ne_one hx₂.symm
    have hne23 : X₂ ≠ X₃ := fun h => by
      have hmem : x₁ * x₂ ∈ X₂ := h ▸ Subgroup.mem_zpowers (x₁ * x₂)
      have hx₁_in : x₁ ∈ X₂ := by
        have := X₂.mul_mem hmem (X₂.inv_mem (Subgroup.mem_zpowers x₂))
        simpa using this
      have : x₁ ∈ X₁ ⊓ X₂ := ⟨Subgroup.mem_zpowers x₁, hx₁_in⟩
      rw [hinf_bot, Subgroup.mem_bot] at this
      rw [this, orderOf_one] at hx₁; exact hp.ne_one hx₁.symm
    have hlift : ∀ Cbar : {H : Subgroup (K ⧸ V) // IsCyclic H},
        ∃ y : K, (Subgroup.zpowers y).map π = Cbar.1 ∧ orderOf y = Nat.card Cbar.1 := by
      rintro ⟨Cbar, hcyc⟩
      obtain ⟨gbar, hgbar⟩ := hcyc.exists_generator
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective V gbar.1
      set m := Nat.card Cbar
      have hm_dvd : m ∣ Nat.card (K ⧸ V) := Subgroup.card_subgroup_dvd_card Cbar
      have hcop : Nat.Coprime p m :=
        hp.coprime_iff_not_dvd.mpr fun h => hndvd (dvd_trans h hm_dvd)
      have hord_gbar : orderOf gbar.1 = m := by
        have h1 : orderOf gbar = m := by
          rw [← Nat.card_zpowers]
          have htop : Subgroup.zpowers gbar = ⊤ := by ext z; simp [hgbar z]
          rw [htop, Subgroup.card_top]
        rwa [Subgroup.orderOf_coe]
      set y := g ^ p
      have hym : y ^ m = 1 := by
        have hgm : g ^ m ∈ V := by
          rw [← QuotientGroup.eq_one_iff]
          change π (g ^ m) = 1
          rw [map_pow, hg, ← hord_gbar, pow_orderOf_eq_one]
        calc y ^ m = (g ^ m) ^ p := by rw [← pow_mul, mul_comm, pow_mul]
          _ = 1 := hV_exp (g ^ m) hgm
      have hord_pi_y : orderOf (π y) = m := by
        change orderOf (π (g ^ p)) = m
        rw [map_pow, hg, orderOf_pow, hord_gbar, hcop.symm.gcd_eq_one, Nat.div_one]
      have hord_y : orderOf y = m :=
        Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hym) (hord_pi_y ▸ orderOf_map_dvd π y)
      refine ⟨y, ?_, hord_y⟩
      apply Subgroup.eq_of_le_of_card_ge
      · rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le]
        change π y ∈ Cbar
        rw [show π y = (gbar.1) ^ p by rw [map_pow, hg]]
        exact Cbar.pow_mem gbar.2 p
      · rw [MonoidHom.map_zpowers, Nat.card_zpowers, hord_pi_y]
    let gen4 : Fin 4 → K := ![1, x₁, x₂, x₁ * x₂]
    let f : Fin 4 × {H : Subgroup (K ⧸ V) // IsCyclic H} → {H : Subgroup K // IsCyclic H} :=
      fun ⟨i, Cbar⟩ => ⟨Subgroup.zpowers (gen4 i * (hlift Cbar).choose), inferInstance⟩
    have hf_map : ∀ i Cbar, (f (i, Cbar)).1.map π = Cbar.1 := by
      intro i Cbar
      have hgi_V : gen4 i ∈ V := by
        fin_cases i
        · exact V.one_mem
        · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers x₁)
        · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers x₂)
        · exact V.mul_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers x₁))
            (Subgroup.mem_sup_right (Subgroup.mem_zpowers x₂))
      have hπ : π (gen4 i * (hlift Cbar).choose) = π (hlift Cbar).choose := by
        have hπg : π (gen4 i) = 1 := (QuotientGroup.eq_one_iff (gen4 i)).mpr hgi_V
        rw [map_mul, hπg, one_mul]
      dsimp [f]
      rw [MonoidHom.map_zpowers, hπ, ← MonoidHom.map_zpowers, (hlift Cbar).choose_spec.1]
    have hf_inj : Function.Injective f := by
      rintro ⟨i₁, C₁⟩ ⟨i₂, C₂⟩ heq
      have hC : C₁ = C₂ := Subtype.ext (by rw [← hf_map i₁ C₁, heq, hf_map i₂ C₂])
      subst hC
      set y := (hlift C₁).choose
      have hy_ord : orderOf y = Nat.card C₁.1 := (hlift C₁).choose_spec.2
      have hy_ndvd : ¬ p ∣ orderOf y := by
        rw [hy_ord]; intro h; exact hndvd (dvd_trans h (Subgroup.card_subgroup_dvd_card C₁.1))
      have hsub_eq : Subgroup.zpowers (gen4 i₁ * y) = Subgroup.zpowers (gen4 i₂ * y) :=
        congrArg Subtype.val heq
      have hgi_ord : ∀ i : Fin 4, i ≠ 0 →
          Subgroup.zpowers (gen4 i * y) = Subgroup.zpowers (gen4 i) ⊔ Subgroup.zpowers y ∧
          Nat.card (Subgroup.zpowers (gen4 i * y)) = p * Nat.card C₁.1 ∧
          Nat.card (Subgroup.zpowers (gen4 i)) = p := by
        intro i hi
        have hord_i : orderOf (gen4 i) = p := by
          fin_cases i
          · exact absurd rfl hi
          · exact hx₁
          · exact hx₂
          · exact hx₃_ord
        have hgi_Z : gen4 i ∈ Subgroup.center K := by
          fin_cases i
          · exact (Subgroup.center K).one_mem
          · exact hz₁
          · exact hz₂
          · exact (Subgroup.center K).mul_mem hz₁ hz₂
        have hcomm : Commute (gen4 i) y := (Subgroup.mem_center_iff.mp hgi_Z y).symm
        have hcop : Nat.Coprime (orderOf (gen4 i)) (orderOf y) := by
          rw [hord_i]; exact hp.coprime_iff_not_dvd.mpr hy_ndvd
        have hord_prod : orderOf (gen4 i * y) = p * Nat.card C₁.1 := by
          rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hord_i, hy_ord]
        have hsup := sup_zpowers_cyclic_props hp hord_i (D := Subgroup.zpowers y) inferInstance
          (fun z _ w hw => by
            rcases hw with ⟨k, rfl⟩
            exact (Commute.zpow_right (Subgroup.mem_center_iff.mp hgi_Z z) k).eq.symm)
          (by rw [Nat.card_zpowers]; exact hy_ndvd)
        have hle : Subgroup.zpowers (gen4 i * y) ≤ Subgroup.zpowers (gen4 i) ⊔ Subgroup.zpowers y := by
          rw [Subgroup.zpowers_le]
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
            (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
        have heq_sup : Subgroup.zpowers (gen4 i * y) = Subgroup.zpowers (gen4 i) ⊔ Subgroup.zpowers y :=
          Subgroup.eq_of_le_of_card_ge hle (by
            rw [Nat.card_zpowers, hord_prod, hsup.2.1, Nat.card_zpowers, hy_ord])
        exact ⟨heq_sup, by rw [Nat.card_zpowers, hord_prod], by rw [Nat.card_zpowers, hord_i]⟩
      by_cases hi1 : i₁ = 0
      · by_cases hi2 : i₂ = 0
        · rw [hi1, hi2]
        · exfalso
          have hcard := congrArg (fun H : Subgroup K => Nat.card H) hsub_eq
          have hL : Nat.card (Subgroup.zpowers (gen4 i₁ * y)) = Nat.card C₁.1 := by
            rw [hi1]
            change Nat.card (Subgroup.zpowers (1 * y)) = Nat.card C₁.1
            rw [one_mul, Nat.card_zpowers, hy_ord]
          have hR : Nat.card (Subgroup.zpowers (gen4 i₂ * y)) = p * Nat.card C₁.1 :=
            (hgi_ord i₂ hi2).2.1
          rw [hL, hR] at hcard
          have hpos : 0 < Nat.card C₁.1 := Nat.card_pos
          have hp_gt : 1 < p := hp.one_lt
          nlinarith
      · by_cases hi2 : i₂ = 0
        · exfalso
          have hcard := congrArg (fun H : Subgroup K => Nat.card H) hsub_eq
          have hL : Nat.card (Subgroup.zpowers (gen4 i₁ * y)) = p * Nat.card C₁.1 :=
            (hgi_ord i₁ hi1).2.1
          have hR : Nat.card (Subgroup.zpowers (gen4 i₂ * y)) = Nat.card C₁.1 := by
            rw [hi2]
            change Nat.card (Subgroup.zpowers (1 * y)) = Nat.card C₁.1
            rw [one_mul, Nat.card_zpowers, hy_ord]
          rw [hL, hR] at hcard
          have hpos : 0 < Nat.card C₁.1 := Nat.card_pos
          have hp_gt : 1 < p := hp.one_lt
          nlinarith
        · have hX_eq : Subgroup.zpowers (gen4 i₁) = Subgroup.zpowers (gen4 i₂) :=
            eq_of_le_cyclic_of_card_eq_prime (C := Subgroup.zpowers (gen4 i₁ * y)) inferInstance hp
              ((hgi_ord i₁ hi1).1 ▸ le_sup_left)
              (hsub_eq ▸ ((hgi_ord i₂ hi2).1 ▸ le_sup_left))
              (hgi_ord i₁ hi1).2.2 (hgi_ord i₂ hi2).2.2
          have : i₁ = i₂ := by
            fin_cases i₁ <;> fin_cases i₂ <;> dsimp [gen4] at hX_eq
            all_goals first | rfl | exact absurd rfl hi1 | exact absurd rfl hi2 |
              exact absurd hX_eq hne | exact absurd hX_eq.symm hne |
              exact absurd hX_eq hne13 | exact absurd hX_eq.symm hne13 |
              exact absurd hX_eq hne23 | exact absurd hX_eq.symm hne23
          rw [this]
    unfold Arxiv.«2604.08040».cyc
    have hle := Nat.card_le_card_of_injective f hf_inj
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 4), Fintype.card_fin] at hle
    exact hle
  exact ⟨hV_card, hV_solv, h2mul, h4mul⟩

lemma two_mul_cyc_le_of_normal_central_disjoint {H : Type*} [Group H] [Fintype H]
    (K : Subgroup H) [K.Normal] {x : H} {p : ℕ} (hp : p.Prime)
    (hx : orderOf x = p) (hxz : x ∈ Subgroup.center H) (hx_not : x ∉ K) :
    2 * Arxiv.«2604.08040».cyc K ≤ Arxiv.«2604.08040».cyc H := by
  classical
  set X := Subgroup.zpowers x
  have hX_card : Nat.card X = p := by rw [Nat.card_zpowers, hx]
  have hinf : K ⊓ X = ⊥ := by
    have hdvd : Nat.card (K ⊓ X : Subgroup H) ∣ p := hX_card ▸ Subgroup.card_dvd_of_le inf_le_right
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · exfalso
      have heq : K ⊓ X = X := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hX_card, hp'])
      have hmem : x ∈ K ⊓ X := by rw [heq]; exact Subgroup.mem_zpowers x
      exact hx_not hmem.1
  let φ : K × X →* (K ⊔ X : Subgroup H) :=
    { toFun := fun ⟨k, y⟩ => ⟨k.1 * y.1, Subgroup.mul_mem _ (Subgroup.mem_sup_left k.2) (Subgroup.mem_sup_right y.2)⟩
      map_one' := by ext; simp
      map_mul' := fun ⟨k₁, y₁⟩ ⟨k₂, y₂⟩ => by
        ext
        have hc : y₁.1 * k₂.1 = k₂.1 * y₁.1 := by
          rcases y₁.2 with ⟨m, hm⟩
          dsimp only at hm
          rw [← hm]
          exact (Commute.zpow_left (Subgroup.mem_center_iff.mp hxz k₂.1).symm m).eq
        simp only [Subgroup.coe_mul]
        calc k₁.1 * k₂.1 * (y₁.1 * y₂.1) = k₁.1 * (k₂.1 * y₁.1) * y₂.1 := by group
          _ = k₁.1 * (y₁.1 * k₂.1) * y₂.1 := by rw [hc]
          _ = k₁.1 * y₁.1 * (k₂.1 * y₂.1) := by group }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨k, y⟩ hky
    have h1 : k.1 * y.1 = 1 := congrArg Subtype.val hky
    have hk_eq : k.1 = y.1⁻¹ := eq_inv_of_mul_eq_one_left h1
    have hmem : k.1 ∈ K ⊓ X := ⟨k.2, hk_eq ▸ X.inv_mem y.2⟩
    rw [hinf, Subgroup.mem_bot] at hmem
    have hy1 : y.1 = 1 := inv_eq_one.mp (hmem.symm.trans hk_eq).symm
    ext <;> [exact hmem; exact hy1]
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    have hle : K ⊔ X ≤ (φ.range).map (K ⊔ X).subtype := by
      rw [sup_le_iff]
      constructor
      · intro k hk; exact ⟨⟨k, Subgroup.mem_sup_left hk⟩, ⟨(⟨k, hk⟩, 1), by ext; simp [φ]⟩, rfl⟩
      · intro y hy; exact ⟨⟨y, Subgroup.mem_sup_right hy⟩, ⟨(1, ⟨y, hy⟩), by ext; simp [φ]⟩, rfl⟩
    rcases hle hw with ⟨u, ⟨ky, hky⟩, hu⟩
    exact ⟨ky, Subtype.ext (by rw [hky]; exact hu)⟩
  let e : (K ⊔ X : Subgroup H) ≃* K × X := (MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm
  let πK : (K ⊔ X : Subgroup H) →* K := (MonoidHom.fst K X).comp e.toMonoidHom
  let πX : (K ⊔ X : Subgroup H) →* X := (MonoidHom.snd K X).comp e.toMonoidHom
  let xX : X := ⟨x, Subgroup.mem_zpowers x⟩
  let f : Bool × {C : Subgroup K // IsCyclic C} → {C : Subgroup (K ⊔ X : Subgroup H) // IsCyclic C} :=
    fun ⟨b, ⟨C, hcyc⟩⟩ =>
      let g := hcyc.exists_generator.choose
      if b then ⟨Subgroup.zpowers (e.symm (g.1, 1)), inferInstance⟩
      else ⟨Subgroup.zpowers (e.symm (g.1, xX)), inferInstance⟩
  have hf_proj : ∀ b C, (f (b, C)).1.map πK = C.1 := by
    rintro b ⟨C, hcyc⟩
    set g := hcyc.exists_generator.choose
    have hg := hcyc.exists_generator.choose_spec
    have hC_eq : Subgroup.zpowers g.1 = C := by
      ext k
      constructor
      · rintro ⟨m, rfl⟩; exact C.zpow_mem g.2 m
      · intro hk; obtain ⟨m, hm⟩ := hg ⟨k, hk⟩; exact ⟨m, congrArg Subtype.val hm⟩
    cases b
    · dsimp [f]
      rw [MonoidHom.map_zpowers]
      have : πK (e.symm (g.1, xX)) = g.1 := by simp [πK]
      rw [this, hC_eq]
    · dsimp [f]
      rw [MonoidHom.map_zpowers]
      have : πK (e.symm (g.1, 1)) = g.1 := by simp [πK]
      rw [this, hC_eq]
  have hnot_eq : ∀ C : {C : Subgroup K // IsCyclic C},
      Subgroup.zpowers (e.symm (C.2.exists_generator.choose.1, 1)) ≠
      Subgroup.zpowers (e.symm (C.2.exists_generator.choose.1, xX)) := by
    intro C hsub
    have hmem : e.symm (C.2.exists_generator.choose.1, xX) ∈
        Subgroup.zpowers (e.symm (C.2.exists_generator.choose.1, 1)) :=
      hsub ▸ Subgroup.mem_zpowers _
    rcases hmem with ⟨m, hm⟩
    have h2 := congrArg πX hm
    have hL : πX ((e.symm (C.2.exists_generator.choose.1, 1)) ^ m) = 1 := by
      rw [map_zpow]
      have : πX (e.symm (C.2.exists_generator.choose.1, 1)) = 1 := by simp [πX]
      rw [this, one_zpow]
    have hR : πX (e.symm (C.2.exists_generator.choose.1, xX)) = xX := by simp [πX]
    change πX ((e.symm (C.2.exists_generator.choose.1, 1)) ^ m) =
        πX (e.symm (C.2.exists_generator.choose.1, xX)) at h2
    rw [hL, hR] at h2
    have hx1 : x = 1 := (congrArg Subtype.val h2).symm
    rw [hx1, orderOf_one] at hx; exact hp.ne_one hx.symm
  have hf_inj : Function.Injective f := by
    rintro ⟨b₁, C₁⟩ ⟨b₂, C₂⟩ heq
    have hC : C₁ = C₂ := Subtype.ext (by rw [← hf_proj b₁ C₁, heq, hf_proj b₂ C₂])
    subst hC
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd (congrArg Subtype.val heq).symm (hnot_eq C₁)
    · exact absurd (congrArg Subtype.val heq) (hnot_eq C₁)
    · rfl
  have h1 : 2 * Arxiv.«2604.08040».cyc K ≤ Arxiv.«2604.08040».cyc (K ⊔ X : Subgroup H) := by
    unfold Arxiv.«2604.08040».cyc
    have hle := Nat.card_le_card_of_injective f hf_inj
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hle
    exact hle
  exact le_trans h1 (cyc_subgroup_le (K ⊔ X : Subgroup H))

/- ### Part 8: Theorem 4.2 (`solvable_of_cyc_lt_two_pow_succ`) -/

theorem two_pow_succ_le_cyc_of_not_isSolvable.{u} :
    ∀ (n : ℕ) (G : Type u) [Group G] [Fintype G], Nat.card G = n →
      ¬ Group.IsSolvable G →
        2 ^ (Arxiv.«2604.08040».numPrimeFactors G + 1) ≤ Arxiv.«2604.08040».cyc G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard hnotsolv
    classical
    rw [numPrimeFactors_eq_natCard]
    set S := (Nat.card G).primeFactors
    have hS_ge2 : 2 ≤ S.card := by
      by_contra hlt
      push Not at hlt
      have : Group.IsNilpotent G := isNilpotent_of_primeFactors_card_le_one (by show S.card ≤ 1; omega)
      exact hnotsolv inferInstance
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    set p := S.min' hS_ne
    have hp_mem : p ∈ S := Finset.min'_mem S hS_ne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_min : ∀ q ∈ S, p ≤ q := fun q hq => Finset.min'_le S q hq
    obtain ⟨x, hx, P, hP_le⟩ := exists_prime_order_comm_sylow hp hp_dvd
    set X := Subgroup.zpowers x
    set H := Subgroup.centralizer (X : Set G)
    set N := sNorm X
    have hX_card : Nat.card X = p := by rw [Nat.card_zpowers, hx]
    by_cases hH_top : H = ⊤
    · have hxz : x ∈ Subgroup.center G := by
        rw [Subgroup.mem_center_iff]
        intro g
        have hg : g ∈ H := by rw [hH_top]; trivial
        exact (hg x (Subgroup.mem_zpowers x)).symm
      have : X.Normal := by
        constructor
        intro y hy g
        rcases hy with ⟨k, rfl⟩
        have hc : Commute g (x ^ k) := Commute.zpow_right (Subgroup.mem_center_iff.mp hxz g) k
        rw [hc.eq, mul_inv_cancel_right]; exact ⟨k, rfl⟩
      have hquot_notsolv : ¬ Group.IsSolvable (G ⧸ X) := by
        intro hqsolv
        have : Group.IsSolvable X :=
          isSolvable_of_card_dvd_prime_pow (k := 1) hp (by rw [hX_card]; simp)
        exact hnotsolv (Group.isSolvable_of_ker_le_range X.subtype (QuotientGroup.mk' X)
          (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))
      have hquot_lt : Nat.card (G ⧸ X) < n := by
        have hmul : p * Nat.card (G ⧸ X) = n := by
          rw [← hcard, ← hX_card, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
        have hpos : 0 < Nat.card (G ⧸ X) := Nat.card_pos
        have hp_gt : 1 < p := hp.one_lt
        nlinarith
      by_cases hp_quot : p ∣ Nat.card (G ⧸ X)
      · have hpf_eq : (Nat.card (G ⧸ X)).primeFactors = S := by
          have hmul : p * Nat.card (G ⧸ X) = Nat.card G := by
            rw [← hX_card, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
          rw [show S = (Nat.card G).primeFactors from rfl, ← hmul,
              Nat.primeFactors_mul hp.ne_zero (Nat.card_pos (α := G ⧸ X)).ne']
          ext q
          simp only [Finset.mem_union, hp.primeFactors, Finset.mem_singleton]
          exact ⟨fun h => Or.inr h, fun h => h.elim (fun heq => by
            subst heq; exact Nat.mem_primeFactors.mpr ⟨hp, hp_quot, (Nat.card_pos (α := G ⧸ X)).ne'⟩) id⟩
        have hIH := ih (Nat.card (G ⧸ X)) hquot_lt (G ⧸ X) rfl hquot_notsolv
        rw [numPrimeFactors_eq_natCard, hpf_eq] at hIH
        rw [cyc_eq_cycPi_univ] at hIH ⊢
        exact le_trans hIH (cycPi_quotient_le X (fun _ _ _ => trivial))
      · have hpf_eq : (Nat.card (G ⧸ X)).primeFactors = S.erase p := by
          have hmul : p * Nat.card (G ⧸ X) = Nat.card G := by
            rw [← hX_card, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
          ext q
          simp only [S, Finset.mem_erase, Nat.mem_primeFactors]
          constructor
          · rintro ⟨hq, hqd, _⟩
            exact ⟨fun hqp => hp_quot (hqp ▸ hqd), hq,
              dvd_trans hqd (by rw [← hmul]; exact dvd_mul_left _ _), (Nat.card_pos (α := G)).ne'⟩
          · rintro ⟨hqne, hq, hqd, _⟩
            rw [← hmul] at hqd
            exact ⟨hq, (hq.dvd_mul.mp hqd).resolve_left (fun h => hqne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)),
              (Nat.card_pos (α := G ⧸ X)).ne'⟩
        have hIH := ih (Nat.card (G ⧸ X)) hquot_lt (G ⧸ X) rfl hquot_notsolv
        rw [numPrimeFactors_eq_natCard, hpf_eq, Finset.card_erase_of_mem hp_mem] at hIH
        rw [cyc_eq_cycPi_univ] at hIH ⊢
        have hdouble := two_mul_cycPi_quotient_le_of_central_prime (PSet := Set.univ) hp hx hxz trivial hp_quot
        calc 2 ^ (S.card + 1) = 2 * 2 ^ (S.card - 1 + 1) := by
              have : S.card + 1 = (S.card - 1 + 1) + 1 := by omega
              rw [this, pow_succ']
          _ ≤ 2 * cycPi (G ⧸ X) Set.univ := Nat.mul_le_mul_left 2 hIH
          _ ≤ cycPi G Set.univ := hdouble
    · have hH_le_N : H ≤ N := Subgroup.centralizer_le_normalizer (X : Set G)
      have hNH_eq1 : (H.subgroupOf N).index = 1 := by
        have h1 : (H.subgroupOf N).index ∣ p - 1 := index_centralizer_in_normalizer_dvd_pred hp hx
        have h2 : (H.subgroupOf N).index ∣ Nat.card G :=
          dvd_trans (Subgroup.index_dvd_card (H.subgroupOf N)) (Subgroup.card_subgroup_dvd_card N)
        by_contra hne1
        obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
        have hq_mem : q ∈ S := Nat.mem_primeFactors.mpr ⟨hq, dvd_trans hqd h2, (Nat.card_pos (α := G)).ne'⟩
        have hq_ge : p ≤ q := hp_min q hq_mem
        have hq_le : q ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) (dvd_trans hqd h1)
        have := hp.two_le
        omega
      have hHN : H = N := by
        have htop : H.subgroupOf N = ⊤ := Subgroup.index_eq_one.mp hNH_eq1
        apply le_antisymm hH_le_N
        intro g hg
        have : (⟨g, hg⟩ : N) ∈ H.subgroupOf N := by rw [htop]; trivial
        exact this
      set k := N.index
      have hk_ne1 : k ≠ 1 := fun h => hH_top (hHN.trans (Subgroup.index_eq_one.mp h))
      have hk_pos : 0 < k := Subgroup.index_ne_zero_of_finite.bot_lt
      have hp_ndvd_k : ¬ p ∣ k := by
        intro hpk
        have : Fact p.Prime := ⟨hp⟩
        have hP_card : Nat.card P = p ^ (Nat.card G).factorization p := P.card_eq_multiplicity
        have hP_dvd_H : Nat.card P ∣ Nat.card H := Subgroup.card_dvd_of_le hP_le
        have hmul : Nat.card H * k = Nat.card G := by rw [hHN]; exact N.card_mul_index
        have hd1 : p ^ (Nat.card G).factorization p * p ∣ Nat.card G := by
          have := mul_dvd_mul (hP_card ▸ hP_dvd_H) hpk
          rwa [hmul] at this
        have hfac_G : (Nat.card G).factorization p + 1 ≤ (Nat.card G).factorization p :=
          (hp.pow_dvd_iff_le_factorization (Nat.card_pos (α := G)).ne').mp (by rw [pow_succ]; exact hd1)
        omega
      have hk_prime_ge3 : ∀ q, q.Prime → q ∣ k → 3 ≤ q := by
        intro q hq hqk
        have hq_dvd_G : q ∣ Nat.card G := dvd_trans hqk (Subgroup.index_dvd_card N)
        have hq_ge : p ≤ q := hp_min q (Nat.mem_primeFactors.mpr ⟨hq, hq_dvd_G, (Nat.card_pos (α := G)).ne'⟩)
        have hq_ne : q ≠ p := fun h => hp_ndvd_k (h ▸ hqk)
        have := hp.two_le; omega
      have hk_ge3 : 3 ≤ k := by
        obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk_ne1
        exact le_trans (hk_prime_ge3 q hq hqk) (Nat.le_of_dvd hk_pos hqk)
      set S1 := S.filter (fun q => q ∣ Nat.card H)
      set T := S.filter (fun q => ¬ q ∣ Nat.card H)
      have hcard_split : S.card = S1.card + T.card :=
        (Finset.card_filter_add_card_filter_not (fun q => q ∣ Nat.card H)).symm
      have hp_dvd_H : p ∣ Nat.card H := by
        have hX_le : X ≤ H := fun y hy z hz => by
          rcases hy with ⟨a, rfl⟩; rcases hz with ⟨b, rfl⟩
          exact ((Commute.refl x).zpow_left b).zpow_right a
        have := Subgroup.card_dvd_of_le hX_le
        rwa [hX_card] at this
      have hp_S1 : p ∈ S1 := Finset.mem_filter.mpr ⟨hp_mem, hp_dvd_H⟩
      have hS1_pos : 1 ≤ S1.card := Finset.card_pos.mpr ⟨p, hp_S1⟩
      let PSet' : Set ℕ := {q | q ≠ p}
      have hp_not : p ∉ PSet' := fun h => h rfl
      have hH_pf : (Nat.card H).primeFactors.filter (· ∈ PSet') = S1.erase p := by
        ext q
        simp only [S1, S, PSet', Finset.mem_erase, Finset.mem_filter, Nat.mem_primeFactors,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hq, hqd, _⟩, hqne⟩
          exact ⟨hqne, ⟨hq, dvd_trans hqd (Subgroup.card_subgroup_dvd_card H),
            (Nat.card_pos (α := G)).ne'⟩, hqd⟩
        · rintro ⟨hqne, ⟨hq, _, _⟩, hqd⟩
          exact ⟨⟨hq, hqd, (Nat.card_pos (α := H)).ne'⟩, hqne⟩
      have hIH_H := two_pow_le_cycPi (Nat.card H) H rfl PSet'
      rw [hH_pf, Finset.card_erase_of_mem hp_S1] at hIH_H
      have hcount := (card_conj_zpowers_mul_cycPi hp hx PSet' hp_not).2
      have hsub_all : Nat.card {C : Subgroup G // IsCyclic C ∧ IsPiSubgroup (insert p PSet') C ∧
          ∀ q, q.Prime → q ∣ Nat.card C → q ∣ Nat.card H} ≤ Arxiv.«2604.08040».cyc G := by
        unfold Arxiv.«2604.08040».cyc
        exact Nat.card_le_card_of_injective (fun ⟨C, h1, _, _⟩ => ⟨C, h1⟩)
          (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ heq => by simpa using heq)
      have hT_dvd_k : ∀ q ∈ T, q.Prime ∧ 3 ≤ q ∧ q ∣ k := by
        intro q hq
        have hqS := (Finset.mem_filter.mp hq).1
        have hq_ndH := (Finset.mem_filter.mp hq).2
        have hq_prime := Nat.prime_of_mem_primeFactors hqS
        have hq_dvd_G := Nat.dvd_of_mem_primeFactors hqS
        have hmul : Nat.card H * k = Nat.card G := by rw [hHN]; exact N.card_mul_index
        rw [← hmul] at hq_dvd_G
        have hqk := (hq_prime.dvd_mul.mp hq_dvd_G).resolve_left hq_ndH
        exact ⟨hq_prime, hk_prime_ge3 q hq_prime hqk, hqk⟩
      by_cases hT0 : T.card = 0
      · have hS1_eq : S1.card = S.card := by omega
        calc 2 ^ (S.card + 1) = 4 * 2 ^ (S1.card - 1) := by
              have : S.card + 1 = (S1.card - 1) + 2 := by omega
              rw [this, pow_add]; ring
          _ ≤ (k + 1) * 2 ^ (S1.card - 1) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (k + 1) * cycPi H PSet' := Nat.mul_le_mul_left _ hIH_H
          _ ≤ Arxiv.«2604.08040».cyc G := le_trans hcount hsub_all
      · by_cases hT2 : 2 ≤ T.card
        · have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
          have hprod_dvd : (∏ q ∈ T, q) ∣ k :=
            prod_primes_dvd_of_forall_dvd fun q hq => ⟨(hT_dvd_k q hq).1, (hT_dvd_k q hq).2.2⟩
          have hk_ge : 3 * 5 ^ (T.card - 1) ≤ k :=
            le_trans (three_mul_five_pow_le_prod_primes_ge_three hT_ne fun q hq =>
              ⟨(hT_dvd_k q hq).1, (hT_dvd_k q hq).2.1⟩) (Nat.le_of_dvd hk_pos hprod_dvd)
          have h2pow : 2 ^ (T.card + 2) ≤ k + 1 :=
            le_trans (two_pow_add_two_le_three_mul_five_pow_add_one hT2) (by omega)
          calc 2 ^ (S.card + 1) = 2 ^ (T.card + 2) * 2 ^ (S1.card - 1) := by
                rw [← pow_add]; congr 1; omega
            _ ≤ (k + 1) * 2 ^ (S1.card - 1) := Nat.mul_le_mul_right _ h2pow
            _ ≤ (k + 1) * cycPi H PSet' := Nat.mul_le_mul_left _ hIH_H
            _ ≤ Arxiv.«2604.08040».cyc G := le_trans hcount hsub_all
        · have hT1 : T.card = 1 := by omega
          have hS1_eq : S1.card = S.card - 1 := by omega
          by_cases hk7 : 7 ≤ k
          · calc 2 ^ (S.card + 1) = 8 * 2 ^ (S1.card - 1) := by
                  have : S.card + 1 = (S1.card - 1) + 3 := by omega
                  rw [this, pow_add]; ring
              _ ≤ (k + 1) * 2 ^ (S1.card - 1) := Nat.mul_le_mul_right _ (by omega)
              _ ≤ (k + 1) * cycPi H PSet' := Nat.mul_le_mul_left _ hIH_H
              _ ≤ Arxiv.«2604.08040».cyc G := le_trans hcount hsub_all
          · have hk_odd : ¬ 2 ∣ k := fun h2 => by
              have := hk_prime_ge3 2 (by decide) h2; omega
            have hk35 : k = 3 ∨ k = 5 := by omega
            let φ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
            set K := φ.ker
            have hK_le_H : K ≤ H := by
              intro g hg
              have h1 : φ g (QuotientGroup.mk (1 : G)) = QuotientGroup.mk (1 : G) := by
                have hφg : φ g = 1 := hg
                rw [hφg]; rfl
              change QuotientGroup.mk (g * 1) = QuotientGroup.mk (1 : G) at h1
              rw [mul_one, QuotientGroup.eq, mul_one] at h1
              exact H.inv_mem_iff.mp h1
            have hK_conj : ∀ g y, y ∈ K → g * y * g⁻¹ ∈ K := fun g y hy => by
              show φ (g * y * g⁻¹) = 1
              rw [map_mul, map_mul, map_inv, (hy : φ y = 1), mul_one, mul_inv_cancel]
            have hK_conj' : ∀ g y, y ∈ K → g⁻¹ * y * g ∈ K := fun g y hy => by
              have := hK_conj g⁻¹ y hy; simpa using this
            have hK_le_conj : ∀ g : G, K ≤ Subgroup.centralizer
                ((X.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) := by
              intro g y hy z hz
              rcases hz with ⟨a, ha, rfl⟩
              have hcomm : a * (g⁻¹ * y * g) = g⁻¹ * y * g * a := hK_le_H (hK_conj' g y hy) a ha
              have := congrArg (fun t => g * t * g⁻¹) hcomm
              simpa [mul_assoc, MulAut.conj_apply] using this
            have hH_lt_n : Nat.card H < n := by
              have hmul : Nat.card H * k = n := by rw [← hcard, hHN]; exact N.card_mul_index
              have hpos : 0 < Nat.card H := Nat.card_pos
              nlinarith
            have hK_lt_n : Nat.card K < n := lt_of_le_of_lt (Subgroup.card_le_of_le hK_le_H) hH_lt_n
            have hfinish_solv_quot : Group.IsSolvable (G ⧸ K) →
                (∀ q, q.Prime → q ∣ (K.subgroupOf H).index → q = p) →
                2 ^ (S.card + 1) ≤ Arxiv.«2604.08040».cyc G := by
              intro hQ_solv hHK_ppow
              have hK_notsolv : ¬ Group.IsSolvable K := fun _ =>
                hnotsolv (Group.isSolvable_of_ker_le_range K.subtype (QuotientGroup.mk' K)
                  (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))
              have hHK_mul : Nat.card K * (K.subgroupOf H).index = Nat.card H := by
                have h1 := (K.subgroupOf H).card_mul_index
                have heq : Nat.card (K.subgroupOf H) = Nat.card K := by
                  apply Nat.card_congr
                  exact
                    { toFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
                      invFun := fun ⟨z, hz⟩ => ⟨⟨z, hK_le_H hz⟩, hz⟩
                      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                      right_inv := fun ⟨_, _⟩ => rfl }
                rwa [heq] at h1
              have hK_pf_sub : S1.erase p ⊆ (Nat.card K).primeFactors := by
                intro q hq
                have hqne := (Finset.mem_erase.mp hq).1
                have hqS1 := (Finset.mem_erase.mp hq).2
                have hq_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS1).1
                have hq_dvd_H := (Finset.mem_filter.mp hqS1).2
                rw [← hHK_mul] at hq_dvd_H
                have hq_dvd_K := (hq_prime.dvd_mul.mp hq_dvd_H).resolve_right
                  (fun h => hqne (hHK_ppow q hq_prime h))
                exact Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_K, (Nat.card_pos (α := K)).ne'⟩
              have hK_pf_le : (Nat.card K).primeFactors ⊆ S1 := by
                intro q hq
                have hq_prime := Nat.prime_of_mem_primeFactors hq
                have hq_dvd_K := Nat.dvd_of_mem_primeFactors hq
                have hq_dvd_H := dvd_trans hq_dvd_K (Subgroup.card_dvd_of_le hK_le_H)
                exact Finset.mem_filter.mpr
                  ⟨Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_trans hq_dvd_H (Subgroup.card_subgroup_dvd_card H),
                    (Nat.card_pos (α := G)).ne'⟩, hq_dvd_H⟩
              by_cases hxK : x ∈ K
              · have hp_dvd_K : p ∣ Nat.card K := by
                  have hX_le_K : X ≤ K := Subgroup.zpowers_le.mpr hxK
                  exact hX_card ▸ Subgroup.card_dvd_of_le hX_le_K
                have hK_pf_eq : (Nat.card K).primeFactors = S1 := by
                  apply Finset.Subset.antisymm hK_pf_le
                  intro q hq
                  by_cases hqp : q = p
                  · subst hqp; exact Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_K, (Nat.card_pos (α := K)).ne'⟩
                  · exact hK_pf_sub (Finset.mem_erase.mpr ⟨hqp, hq⟩)
                obtain ⟨g, hg_notN⟩ : ∃ g : G, g ∉ N := by
                  by_contra hall; push Not at hall
                  exact hH_top (hHN.trans (eq_top_iff.mpr fun g _ => hall g))
                set x₁ : K := ⟨x, hxK⟩
                set x₂ : K := ⟨g * x * g⁻¹, hK_conj g x hxK⟩
                have hx₁_ord : orderOf x₁ = p := by rwa [Subgroup.orderOf_mk]
                have hx₂_ord : orderOf x₂ = p := by
                  rw [Subgroup.orderOf_mk]
                  have : g * x * g⁻¹ = MulAut.conj g x := rfl
                  rw [this, MulEquiv.orderOf_eq, hx]
                have hx₁_Z : x₁ ∈ Subgroup.center K := by
                  rw [Subgroup.mem_center_iff]
                  intro y; apply Subtype.ext
                  exact (hK_le_H y.2 x (Subgroup.mem_zpowers x)).symm
                have hx₂_Z : x₂ ∈ Subgroup.center K := by
                  rw [Subgroup.mem_center_iff]
                  intro y; apply Subtype.ext
                  exact (hK_le_conj g y.2 (g * x * g⁻¹) ⟨x, Subgroup.mem_zpowers x, rfl⟩).symm
                have hne_X : Subgroup.zpowers x₁ ≠ Subgroup.zpowers x₂ := by
                  intro heq
                  apply hg_notN
                  rw [Subgroup.mem_normalizer_iff]
                  have hmap : (Subgroup.zpowers x₁).map K.subtype = (Subgroup.zpowers x₂).map K.subtype :=
                    congrArg (fun L => L.map K.subtype) heq
                  rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers] at hmap
                  have hx_eq_conj : X = Subgroup.zpowers (g * x * g⁻¹) := hmap
                  intro a
                  constructor
                  · rintro ⟨m, rfl⟩
                    have h1 : g * x ^ m * g⁻¹ = (g * x * g⁻¹) ^ m := conj_zpow.symm
                    rw [h1, hx_eq_conj]; exact ⟨m, rfl⟩
                  · intro hga
                    rw [hx_eq_conj] at hga
                    rcases hga with ⟨m, hm⟩
                    dsimp only at hm
                    have h1 : (g * x * g⁻¹) ^ m = g * x ^ m * g⁻¹ := conj_zpow
                    rw [h1] at hm
                    have ha : a = x ^ m := by
                      have := congrArg (fun t => g⁻¹ * t * g) hm
                      simpa [mul_assoc] using this.symm
                    rw [ha]; exact ⟨m, rfl⟩
                set V := Subgroup.zpowers x₁ ⊔ Subgroup.zpowers x₂
                have hV_norm : (Subgroup.zpowers x₁ ⊔ Subgroup.zpowers x₂).Normal := by
                  have hV_le_Z : V ≤ Subgroup.center K :=
                    sup_le (Subgroup.zpowers_le.mpr hx₁_Z) (Subgroup.zpowers_le.mpr hx₂_Z)
                  constructor
                  intro v hv k'
                  have hc : k' * v = v * k' := Subgroup.mem_center_iff.mp (hV_le_Z hv) k'
                  rwa [hc, mul_inv_cancel_right]
                have : V.Normal := hV_norm
                have hV := cyc_ge_of_two_central_prime_subgroups hp hx₁_ord hx₂_ord hx₁_Z hx₂_Z hne_X
                have hV_card : Nat.card V = p ^ 2 := hV.1
                have : Group.IsSolvable V := hV.2.1
                have hKV_notsolv : ¬ Group.IsSolvable (K ⧸ V) := fun _ =>
                  hK_notsolv (Group.isSolvable_of_ker_le_range V.subtype (QuotientGroup.mk' V)
                    (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))
                have hKV_lt : Nat.card (K ⧸ V) < n := by
                  have hle : Nat.card (K ⧸ V) ≤ Nat.card K :=
                    Nat.le_of_dvd Nat.card_pos (Subgroup.card_quotient_dvd_card V)
                  omega
                by_cases hp_KV : p ∣ Nat.card (K ⧸ V)
                · have hpf_KV : (Nat.card (K ⧸ V)).primeFactors = S1 := by
                    have hmul : p ^ 2 * Nat.card (K ⧸ V) = Nat.card K := by
                      rw [← hV_card, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
                    rw [← hK_pf_eq, ← hmul, Nat.primeFactors_mul (pow_ne_zero 2 hp.ne_zero)
                        (Nat.card_pos (α := K ⧸ V)).ne',
                        Nat.primeFactors_pow p (by decide), hp.primeFactors]
                    ext q; simp only [Finset.mem_union, Finset.mem_singleton]
                    exact ⟨fun h => Or.inr h, fun h => h.elim (fun heq => by
                      subst heq; exact Nat.mem_primeFactors.mpr ⟨hp, hp_KV, (Nat.card_pos (α := K ⧸ V)).ne'⟩) id⟩
                  have hIH_KV := ih (Nat.card (K ⧸ V)) hKV_lt (K ⧸ V) rfl hKV_notsolv
                  rw [numPrimeFactors_eq_natCard, hpf_KV] at hIH_KV
                  calc 2 ^ (S.card + 1) = 2 * 2 ^ (S1.card + 1) := by
                        have : S.card + 1 = (S1.card + 1) + 1 := by omega
                        rw [this, pow_succ']
                    _ ≤ 2 * Arxiv.«2604.08040».cyc (K ⧸ V) := Nat.mul_le_mul_left 2 hIH_KV
                    _ ≤ Arxiv.«2604.08040».cyc K := hV.2.2.1
                    _ ≤ Arxiv.«2604.08040».cyc G := cyc_subgroup_le K
                · have hpf_KV : (Nat.card (K ⧸ V)).primeFactors = S1.erase p := by
                    have hmul : p ^ 2 * Nat.card (K ⧸ V) = Nat.card K := by
                      rw [← hV_card, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
                    ext q
                    rw [← hK_pf_eq]
                    simp only [Finset.mem_erase, Nat.mem_primeFactors]
                    constructor
                    · rintro ⟨hq, hqd, _⟩
                      exact ⟨fun hqp => hp_KV (hqp ▸ hqd), hq,
                        dvd_trans hqd (by rw [← hmul]; exact dvd_mul_left _ _), (Nat.card_pos (α := K)).ne'⟩
                    · rintro ⟨hqne, hq, hqd, _⟩
                      rw [← hmul] at hqd
                      have hnd : ¬ q ∣ p ^ 2 := fun h => hqne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))
                      exact ⟨hq, (hq.dvd_mul.mp hqd).resolve_left hnd, (Nat.card_pos (α := K ⧸ V)).ne'⟩
                  have hIH_KV := ih (Nat.card (K ⧸ V)) hKV_lt (K ⧸ V) rfl hKV_notsolv
                  rw [numPrimeFactors_eq_natCard, hpf_KV, Finset.card_erase_of_mem hp_S1] at hIH_KV
                  calc 2 ^ (S.card + 1) = 4 * 2 ^ (S1.card - 1 + 1) := by
                        have : S.card + 1 = (S1.card - 1 + 1) + 2 := by omega
                        rw [this, pow_add]; ring
                    _ ≤ 4 * Arxiv.«2604.08040».cyc (K ⧸ V) := Nat.mul_le_mul_left 4 hIH_KV
                    _ ≤ Arxiv.«2604.08040».cyc K := hV.2.2.2 hp_KV
                    _ ≤ Arxiv.«2604.08040».cyc G := cyc_subgroup_le K
              · by_cases hp_K : p ∣ Nat.card K
                · have hK_pf_eq : (Nat.card K).primeFactors = S1 := by
                    apply Finset.Subset.antisymm hK_pf_le
                    intro q hq
                    by_cases hqp : q = p
                    · subst hqp; exact Nat.mem_primeFactors.mpr ⟨hp, hp_K, (Nat.card_pos (α := K)).ne'⟩
                    · exact hK_pf_sub (Finset.mem_erase.mpr ⟨hqp, hq⟩)
                  have hIH_K := ih (Nat.card K) hK_lt_n K rfl hK_notsolv
                  rw [numPrimeFactors_eq_natCard, hK_pf_eq] at hIH_K
                  set K_H : Subgroup H := K.subgroupOf H
                  have : K_H.Normal := by
                    constructor; intro y hy h
                    exact hK_conj h.1 y.1 hy
                  have hx_in_H : x ∈ H := fun y hy => by
                    rcases hy with ⟨m, rfl⟩
                    exact (Commute.zpow_left (Commute.refl x) m).eq
                  set xH : H := ⟨x, hx_in_H⟩
                  have hxH_ord : orderOf xH = p := by rwa [Subgroup.orderOf_mk]
                  have hxH_Z : xH ∈ Subgroup.center H := by
                    rw [Subgroup.mem_center_iff]; intro h; apply Subtype.ext
                    exact (h.2 x (Subgroup.mem_zpowers x)).symm
                  have hxH_not : xH ∉ K_H := hxK
                  have h2K := two_mul_cyc_le_of_normal_central_disjoint K_H hp hxH_ord hxH_Z hxH_not
                  have heq_KH : Arxiv.«2604.08040».cyc K_H = Arxiv.«2604.08040».cyc K := by
                    rw [cyc_eq_cycPi_univ, cyc_eq_cycPi_univ]
                    exact cycPi_congr
                      { toFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
                        invFun := fun ⟨z, hz⟩ => ⟨⟨z, hK_le_H hz⟩, hz⟩
                        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                        right_inv := fun ⟨_, _⟩ => rfl
                        map_mul' := fun _ _ => rfl } Set.univ
                  rw [heq_KH] at h2K
                  calc 2 ^ (S.card + 1) = 2 * 2 ^ (S1.card + 1) := by
                        have : S.card + 1 = (S1.card + 1) + 1 := by omega
                        rw [this, pow_succ']
                    _ ≤ 2 * Arxiv.«2604.08040».cyc K := Nat.mul_le_mul_left 2 hIH_K
                    _ ≤ Arxiv.«2604.08040».cyc H := h2K
                    _ ≤ Arxiv.«2604.08040».cyc G := cyc_subgroup_le H
                · have hK_pf_eq : (Nat.card K).primeFactors = S1.erase p := by
                    apply Finset.Subset.antisymm _ hK_pf_sub
                    intro q hq
                    exact Finset.mem_erase.mpr ⟨fun hqp => hp_K (hqp ▸ Nat.dvd_of_mem_primeFactors hq), hK_pf_le hq⟩
                  have hIH_K := ih (Nat.card K) hK_lt_n K rfl hK_notsolv
                  rw [numPrimeFactors_eq_natCard, hK_pf_eq, Finset.card_erase_of_mem hp_S1] at hIH_K
                  have hcyc_K_le_H : Arxiv.«2604.08040».cyc K ≤ cycPi H PSet' := by
                    rw [cyc_eq_cycPi_univ]
                    have h1 : cycPi K Set.univ ≤ cycPi K PSet' := by
                      unfold cycPi
                      exact Nat.card_le_card_of_injective
                        (fun ⟨C, hc, _⟩ => ⟨C, hc, fun q hq hd hqp =>
                          hp_K (hqp ▸ dvd_trans hd (Subgroup.card_subgroup_dvd_card C))⟩)
                        (fun ⟨_, _, _⟩ ⟨_, _, _⟩ heq => by simpa using heq)
                    have h2 : cycPi K PSet' = cycPi (K.subgroupOf H) PSet' :=
                      cycPi_congr
                        { toFun := fun ⟨z, hz⟩ => ⟨⟨z, hK_le_H hz⟩, hz⟩
                          invFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
                          left_inv := fun ⟨_, _⟩ => rfl
                          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                          map_mul' := fun _ _ => rfl } PSet'
                    exact le_trans h1 (h2 ▸ cycPi_subgroup_le (K.subgroupOf H) PSet')
                  calc 2 ^ (S.card + 1) = 4 * 2 ^ (S1.card - 1 + 1) := by
                        have : S.card + 1 = (S1.card - 1 + 1) + 2 := by omega
                        rw [this, pow_add]; ring
                    _ ≤ (k + 1) * 2 ^ (S1.card - 1 + 1) := Nat.mul_le_mul_right _ (by omega)
                    _ ≤ (k + 1) * cycPi H PSet' := Nat.mul_le_mul_left _ (le_trans hIH_K hcyc_K_le_H)
                    _ ≤ Arxiv.«2604.08040».cyc G := le_trans hcount hsub_all
            rcases hk35 with hk3 | hk5
            · have hcard_GH : Fintype.card (G ⧸ H) = 3 := by
                rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hHN]
                exact hk3
              have hGK_dvd6 : Nat.card (G ⧸ K) ∣ 6 := by
                have h1 := Subgroup.card_dvd_of_injective _ (QuotientGroup.kerLift_injective φ)
                rw [Nat.card_eq_fintype_card (α := Equiv.Perm (G ⧸ H)), Fintype.card_perm, hcard_GH] at h1
                exact h1
              have hQ_solv : Group.IsSolvable (G ⧸ K) := isSolvable_of_card_dvd_six hGK_dvd6
              have hHK_dvd2 : (K.subgroupOf H).index ∣ 2 := by
                have hmul : 3 * (K.subgroupOf H).index = Nat.card (G ⧸ K) := by
                  have h1 := K.card_mul_index
                  have h2 := H.card_mul_index
                  have h3 := (K.subgroupOf H).card_mul_index
                  have heq : Nat.card (K.subgroupOf H) = Nat.card K := by
                    apply Nat.card_congr
                    exact
                      { toFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
                        invFun := fun ⟨z, hz⟩ => ⟨⟨z, hK_le_H hz⟩, hz⟩
                        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                        right_inv := fun ⟨_, _⟩ => rfl }
                  rw [heq] at h3
                  have hHidx : H.index = 3 := by rw [hHN]; exact hk3
                  rw [hHidx] at h2
                  rw [← Subgroup.index_eq_card]
                  have h4 : Nat.card K * (3 * (K.subgroupOf H).index) = Nat.card K * K.index := by
                    calc Nat.card K * (3 * (K.subgroupOf H).index)
                        = (Nat.card K * (K.subgroupOf H).index) * 3 := by ring
                      _ = Nat.card H * 3 := by rw [h3]
                      _ = Nat.card G := h2
                      _ = Nat.card K * K.index := h1.symm
                  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h4
                exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp (hmul.symm ▸ hGK_dvd6)
              apply hfinish_solv_quot hQ_solv
              intro q hq hqd
              have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (dvd_trans hqd hHK_dvd2)
              have h2S : 2 ∈ S := Nat.mem_primeFactors.mpr
                ⟨by decide, hq2 ▸ dvd_trans hqd (dvd_trans (Subgroup.index_dvd_card _) (Subgroup.card_subgroup_dvd_card H)),
                  (Nat.card_pos (α := G)).ne'⟩
              have hp_le2 : p ≤ 2 := hp_min 2 h2S
              have hp_ge2 : 2 ≤ p := hp.two_le
              omega
            · have hcard_GH : Fintype.card (G ⧸ H) = 5 := by
                rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hHN]
                exact hk5
              have h5_mul : 5 * (K.subgroupOf H).index = Nat.card (G ⧸ K) := by
                have h1 := K.card_mul_index
                have h2 := H.card_mul_index
                have h3 := (K.subgroupOf H).card_mul_index
                have heq : Nat.card (K.subgroupOf H) = Nat.card K := by
                  apply Nat.card_congr
                  exact
                    { toFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
                      invFun := fun ⟨z, hz⟩ => ⟨⟨z, hK_le_H hz⟩, hz⟩
                      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                      right_inv := fun ⟨_, _⟩ => rfl }
                rw [heq] at h3
                have hHidx : H.index = 5 := by rw [hHN]; exact hk5
                rw [hHidx] at h2
                rw [← Subgroup.index_eq_card]
                have h4 : Nat.card K * (5 * (K.subgroupOf H).index) = Nat.card K * K.index := by
                  calc Nat.card K * (5 * (K.subgroupOf H).index)
                      = (Nat.card K * (K.subgroupOf H).index) * 5 := by ring
                    _ = Nat.card H * 5 := by rw [h3]
                    _ = Nat.card G := h2
                    _ = Nat.card K * K.index := h1.symm
                exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h4
              let eQ : (G ⧸ K) ≃* φ.range := QuotientGroup.quotientKerEquivRange φ
              have hQ_card : Nat.card φ.range = Nat.card (G ⧸ K) := Nat.card_congr eQ.symm.toEquiv
              have h5_Q : 5 ∣ Nat.card φ.range := by rw [hQ_card, ← h5_mul]; exact dvd_mul_right 5 _
              rcases perm_five_subgroup_dichotomy hcard_GH φ.range h5_Q with ⟨_, hQ20⟩ | hQ_n5_6
              · have hGK_solv : Group.IsSolvable (G ⧸ K) :=
                  Group.isSolvable_of_isSolvable_injective eQ.injective
                have hHK_dvd4 : (K.subgroupOf H).index ∣ 4 := by
                  rw [hQ_card, ← h5_mul] at hQ20
                  exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)).mp hQ20
                apply hfinish_solv_quot hGK_solv
                intro q hq hqd
                have hq2 : q = 2 :=
                  (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow (n := 2) (dvd_trans hqd hHK_dvd4))
                have h2S : 2 ∈ S := Nat.mem_primeFactors.mpr
                  ⟨by decide, hq2 ▸ dvd_trans hqd (dvd_trans (Subgroup.index_dvd_card _) (Subgroup.card_subgroup_dvd_card H)),
                    (Nat.card_pos (α := G)).ne'⟩
                have hp_le2 : p ≤ 2 := hp_min 2 h2S
                have hp_ge2 : 2 ≤ p := hp.two_le
                omega
              · obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hT1
                have hr_mem : r ∈ T := by rw [hr_eq]; exact Finset.mem_singleton_self r
                obtain ⟨hr_prime, _, hr_dvd_k⟩ := hT_dvd_k r hr_mem
                have hr5 : r = 5 := by
                  rw [hk5] at hr_dvd_k
                  exact (Nat.prime_dvd_prime_iff_eq hr_prime (by decide)).mp hr_dvd_k
                subst hr5
                have h5_ndvd_H : ¬ 5 ∣ Nat.card H := (Finset.mem_filter.mp hr_mem).2
                have h5_dvd_G : 5 ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr_mem).1
                have : Fact (Nat.Prime 5) := ⟨by decide⟩
                obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_natCard 5 h5_dvd_G
                set Y := Subgroup.zpowers y
                have hY_card : Nat.card Y = 5 := by rw [Nat.card_zpowers, hy]
                set Ybar : Subgroup φ.range := Y.map φ.rangeRestrict
                have hYbar_card : Nat.card Ybar = 5 := by
                  have hker_inf : Y ⊓ K = ⊥ := by
                    have h1 : Nat.card (Y ⊓ K : Subgroup G) ∣ 5 := hY_card ▸ Subgroup.card_dvd_of_le inf_le_left
                    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h1 with hbot | h5'
                    · exact Subgroup.eq_bot_of_card_eq _ hbot
                    · exfalso
                      have h5K : 5 ∣ Nat.card K := h5' ▸ Subgroup.card_dvd_of_le inf_le_right
                      exact h5_ndvd_H (dvd_trans h5K (Subgroup.card_dvd_of_le hK_le_H))
                  have hinj : Function.Injective (φ.rangeRestrict.comp Y.subtype) := by
                    rw [injective_iff_map_eq_one]
                    rintro ⟨z, hz⟩ h1
                    have hzK : z ∈ K := congrArg Subtype.val h1
                    have : z ∈ Y ⊓ K := ⟨hz, hzK⟩
                    rw [hker_inf, Subgroup.mem_bot] at this
                    exact Subtype.ext this
                  have hcard_eq : Nat.card Ybar = Nat.card Y := by
                    apply Nat.card_congr
                    refine (Equiv.ofBijective
                      (fun z : Y => (⟨φ.rangeRestrict z.1, ⟨z.1, z.2, rfl⟩⟩ : Ybar))
                      ⟨fun a b hab => hinj (congrArg Subtype.val hab),
                       fun ⟨w, z, hz, hw⟩ => ⟨⟨z, hz⟩, Subtype.ext hw⟩⟩).symm
                  rw [hcard_eq, hY_card]
                have hYbar_idx6 : (sNorm Ybar).index = 6 := hQ_n5_6 Ybar hYbar_card
                set M : Subgroup G := (sNorm Ybar).comap φ.rangeRestrict
                have hM_idx6 : M.index = 6 := by
                  rw [Subgroup.index_comap_of_surjective _ φ.rangeRestrict_surjective, hYbar_idx6]
                have hNM : sNorm Y ≤ M := by
                  intro g hg
                  show φ.rangeRestrict g ∈ sNorm Ybar
                  rw [Subgroup.mem_normalizer_iff]
                  intro w
                  constructor
                  · rintro ⟨a, ha, rfl⟩
                    refine ⟨g * a * g⁻¹, (Subgroup.mem_normalizer_iff.mp hg a).mp ha, ?_⟩
                    simp
                  · intro hw
                    rcases hw with ⟨b, hb, hbeq⟩
                    refine ⟨g⁻¹ * b * g, ?_, ?_⟩
                    · exact (Subgroup.mem_normalizer_iff.mp hg (g⁻¹ * b * g)).mpr
                        (by simpa [mul_assoc] using hb)
                    · have h1 : φ.rangeRestrict g * φ.rangeRestrict (g⁻¹ * b * g) * (φ.rangeRestrict g)⁻¹ =
                          φ.rangeRestrict b := by simp [mul_assoc]
                      have h2 : φ.rangeRestrict g * w * (φ.rangeRestrict g)⁻¹ = φ.rangeRestrict b := hbeq.symm
                      exact mul_left_cancel (mul_right_cancel (h1.trans h2.symm))
                have hM_cop : ∀ q, q.Prime → 5 < q → ¬ q ∣ M.index := fun q hq hq5 hd => by
                  rw [hM_idx6] at hd
                  have hle : q ≤ 6 := Nat.le_of_dvd (by decide) hd
                  have hq6 : q = 6 := le_antisymm hle hq5
                  rw [hq6] at hq
                  exact absurd hq (by decide)
                have hB_bound := card_cyc_div_prime_ge (r := 5) (by decide) hy M hNM hM_cop
                rw [hM_idx6] at hB_bound
                have h6_dvd_G : 6 ∣ Nat.card G := hM_idx6 ▸ Subgroup.index_dvd_card M
                have h2S : 2 ∈ S := Nat.mem_primeFactors.mpr
                  ⟨by decide, dvd_trans (by decide : 2 ∣ 6) h6_dvd_G, (Nat.card_pos (α := G)).ne'⟩
                have h3S : 3 ∈ S := Nat.mem_primeFactors.mpr
                  ⟨by decide, dvd_trans (by decide : 3 ∣ 6) h6_dvd_G, (Nat.card_pos (α := G)).ne'⟩
                have h5S : 5 ∈ S := (Finset.mem_filter.mp hr_mem).1
                have hfilter5 : S.filter (fun q => 5 < q) = ((S.erase 2).erase 3).erase 5 := by
                  ext q
                  simp only [Finset.mem_filter, Finset.mem_erase]
                  constructor
                  · intro ⟨hqS, hq5⟩
                    exact ⟨ne_of_gt hq5, ne_of_gt (lt_trans (by decide) hq5),
                      ne_of_gt (lt_trans (by decide) hq5), hqS⟩
                  · intro ⟨hq5, hq3, hq2, hqS⟩
                    refine ⟨hqS, ?_⟩
                    have hqp := Nat.prime_of_mem_primeFactors hqS
                    have hq_ge2 := hqp.two_le
                    by_contra hle; push Not at hle
                    interval_cases q
                    · exact hq2 rfl
                    · exact hq3 rfl
                    · norm_num at hqp
                    · exact hq5 rfl
                have h3_in : 3 ∈ S.erase 2 := Finset.mem_erase.mpr ⟨by decide, h3S⟩
                have h5_in : 5 ∈ (S.erase 2).erase 3 :=
                  Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h5S⟩⟩
                have hS_ge3 : 3 ≤ S.card := by
                  have hsub3 : ({2, 3, 5} : Finset ℕ) ⊆ S := by
                    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                    rcases hq with rfl | rfl | rfl <;> assumption
                  have := Finset.card_le_card hsub3
                  simpa using this
                have hcard_gt5 : (S.filter (fun q => 5 < q)).card = S.card - 3 := by
                  rw [hfilter5, Finset.card_erase_of_mem h5_in, Finset.card_erase_of_mem h3_in,
                      Finset.card_erase_of_mem h2S]
                  omega
                rw [hcard_gt5] at hB_bound
                let A := {C : Subgroup G // IsCyclic C ∧ IsPiSubgroup (insert p PSet') C ∧
                  ∀ q, q.Prime → q ∣ Nat.card C → q ∣ Nat.card H}
                let B := {C : Subgroup G // IsCyclic C ∧ 5 ∣ Nat.card C}
                have hdisj : Nat.card A + Nat.card B ≤ Arxiv.«2604.08040».cyc G := by
                  unfold Arxiv.«2604.08040».cyc
                  let incl : A ⊕ B → {C : Subgroup G // IsCyclic C} := fun z =>
                    match z with
                    | Sum.inl ⟨C, h1, _, _⟩ => ⟨C, h1⟩
                    | Sum.inr ⟨C, h1, _⟩ => ⟨C, h1⟩
                  have hinj : Function.Injective incl := by
                    rintro (⟨C₁, _, _, hH₁⟩ | ⟨C₁, _, h5₁⟩) (⟨C₂, _, _, hH₂⟩ | ⟨C₂, _, h5₂⟩) heq
                    · simp only [incl, Subtype.mk.injEq] at heq; subst heq; rfl
                    · simp only [incl, Subtype.mk.injEq] at heq; subst heq
                      exact absurd (hH₁ 5 (by decide) h5₂) h5_ndvd_H
                    · simp only [incl, Subtype.mk.injEq] at heq; subst heq
                      exact absurd (hH₂ 5 (by decide) h5₁) h5_ndvd_H
                    · simp only [incl, Subtype.mk.injEq] at heq; subst heq; rfl
                  have := Nat.card_le_card_of_injective incl hinj
                  rwa [Nat.card_sum] at this
                have hA_ge : 6 * 2 ^ (S.card - 2) ≤ Nat.card A := by
                  have hS1_eq2 : S1.card - 1 = S.card - 2 := by omega
                  calc 6 * 2 ^ (S.card - 2)
                      = (k + 1) * 2 ^ (S1.card - 1) := by rw [hk5, hS1_eq2]
                    _ ≤ (k + 1) * cycPi H PSet' := Nat.mul_le_mul_left _ hIH_H
                    _ ≤ Nat.card A := hcount
                have hB_ge : 3 * 2 ^ (S.card - 2) ≤ Nat.card B := by
                  have hexp : S.card - 2 = (S.card - 3) + 1 := by omega
                  calc 3 * 2 ^ (S.card - 2) = 6 * 2 ^ (S.card - 3) := by rw [hexp, pow_succ']; ring
                    _ ≤ Nat.card B := hB_bound
                calc 2 ^ (S.card + 1) = 8 * 2 ^ (S.card - 2) := by
                      have : S.card + 1 = (S.card - 2) + 3 := by omega
                      rw [this, pow_add]; ring
                  _ ≤ 6 * 2 ^ (S.card - 2) + 3 * 2 ^ (S.card - 2) := by
                      have : 0 ≤ 2 ^ (S.card - 2) := Nat.zero_le _
                      omega
                  _ ≤ Nat.card A + Nat.card B := Nat.add_le_add hA_ge hB_ge
                  _ ≤ Arxiv.«2604.08040».cyc G := hdisj

theorem nilpotent_of_cyc_lt_proof (G : Type*) [Group G] [Fintype G]
    (h : Arxiv.«2604.08040».cyc G < 5 * 2 ^ (Arxiv.«2604.08040».numPrimeFactors G - 2)) :
    Group.IsNilpotent G := by
  by_contra hnot
  have hge := five_mul_two_pow_le_cyc_of_not_isNilpotent (Nat.card G) G rfl hnot
  omega

theorem solvable_of_cyc_lt_two_pow_succ_proof (G : Type*) [Group G] [Fintype G]
    (h : Arxiv.«2604.08040».cyc G < 2 ^ (Arxiv.«2604.08040».numPrimeFactors G + 1)) :
    Group.IsSolvable G := by
  by_contra hnot
  have hge := two_pow_succ_le_cyc_of_not_isSolvable (Nat.card G) G rfl hnot
  omega

end Arxiv2604Proof

namespace Arxiv.«2604.08040»

variable (G : Type*) [Group G] [Fintype G]

public theorem nilpotent_of_cyc_lt (h : cyc G < 5 * 2 ^ (numPrimeFactors G - 2)) :
    Group.IsNilpotent G :=
  Arxiv2604Proof.nilpotent_of_cyc_lt_proof G h

public theorem solvable_of_cyc_lt_two_pow_succ (h : cyc G < 2 ^ (numPrimeFactors G + 1)) :
    Group.IsSolvable G :=
  Arxiv2604Proof.solvable_of_cyc_lt_two_pow_succ_proof G h

end Arxiv.«2604.08040»
