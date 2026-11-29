# Nilpotency and Solvability via Cyclic Subgroup Counts (Das–Dey–Sharma 2026, Lean 4)

A standalone, sorry-free Lean 4 (`v4.35.0-rc2`) formalization proving two theorems from [`FormalConjectures/Arxiv/2604.08040/Conjecture5_5.lean`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2604.08040/Conjecture5_5.lean):

- `Arxiv.«2604.08040».nilpotent_of_cyc_lt` (Theorem 3.1): $\operatorname{cyc}(G) < 5 \cdot 2^{\pi(G) - 2} \implies G$ is nilpotent
- `Arxiv.«2604.08040».solvable_of_cyc_lt_two_pow_succ` (Theorem 4.2): $\operatorname{cyc}(G) < 2^{\pi(G) + 1} \implies G$ is solvable

## Verification

```bash
lake build
lake env leanchecker Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```
