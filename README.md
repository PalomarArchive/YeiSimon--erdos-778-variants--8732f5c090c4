# Erdős Problem 778: Solved Variants (Lean 4 Formalization)

This repository contains complete, `sorry`-free Lean 4 formal proofs of all six solved variant
theorems of [Erdős Problem 778](https://www.erdosproblems.com/778) as stated in
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/778.lean),
following Malekshahian and Spiro (2024) and adapting Gebauer (2012).

## Scope and Compared Theorems

All six theorems are stated in [`Challenge.lean`](Challenge.lean) using the exact definitions
from `FormalConjectures/ErdosProblems/778.lean` (and `Set.partialDensity` / `Set.lowerDensity`
from `FormalConjecturesForMathlib/Data/Set/Density.lean`) and proved in
[`Solution.lean`](Solution.lean):

| Theorem | Mathematical statement | Source |
|---|---|---|
| `Erdos778.erdos_778.variants.clique_succ` | If Alice wins `Clique(n)` ($n \ge 2$), Bob wins `Clique(n+1)` and `Clique(n+2)` | [MaSp24, Props. 5–6] |
| `Erdos778.erdos_778.variants.clique_add_three` | If Alice wins `Clique(n)` ($n \ge 25$), Bob wins `Clique(n+3)` | [MaSp24, Prop. 7 & Rem. 8] |
| `Erdos778.erdos_778.variants.clique_density` | $\{n \mid \neg \text{AliceWinsClique } n\}$ has lower density $\ge 3/4$ | [MaSp24, Thm. 1] |
| `Erdos778.erdos_778.variants.biased_four` | For all sufficiently large $n$, Bob wins the $(1,4)$-biased clique game `Clique_{(1,4)}(n)` | [MaSp24, Thm. 3]; [Ge12, Thm. 2] |
| `Erdos778.erdos_778.variants.star_succ` | If Alice wins `Star(n)` ($n \ge 3$), Bob wins `Star(n+1)` and `Star(n+2)` | [MaSp24, Props. 9–10] |
| `Erdos778.erdos_778.variants.star_density` | $\{n \mid \neg \text{AliceWinsStar } n\}$ has lower density $\ge 2/3$ | [MaSp24, Thm. 2] |

The three open questions of Erdős Problem 778 (`erdos_778.parts.i`, `parts.ii`, `parts.iii`)
remain open and are not claimed here.

## Proof Architecture

- `Erdos778Proof/Defs.lean`: Exact game and density definitions matching `Challenge.lean`, plus
  `Set.partialDensity_le_one` and `Erdos778.card_boardEdges`.
- `Erdos778Proof/GameCore.lean`: Win-generic properties of `FirstWins` for unbiased games:
  fuel monotonicity (`fuel_down`, `fuel_up`), red monotonicity (`grow_red`), pre-claiming
  (`swap_give`), and turn-bridge lemmas (`flip`).
- `Erdos778Proof/CliqueSucc.lean`: Strategy-stealing proofs for `K_{n+1}` and `K_{n+2}`
  (`not_alice_succ`, `not_alice_succ2`, `clique_succ_proof`). Bob simulates Alice's winning
  strategy on a $K_n$ sub-board avoiding special vertices containing Alice's opening move,
  pairing star edges at the two special vertices in the $K_{n+2}$ case.
- `Erdos778Proof/CliqueAddThree.lean`: Strategy-stealing proof for `K_{n+3}` when $n \ge 25$
  (`not_alice_add_three`, `clique_add_three_proof`), using three special vertices $u, v_1, v_2$,
  a seven-case opening split, star-edge pairing between $v_1$ and $v_2$, and the proved Ramsey
  bound $R(3,4) \le 10$ ([MaSp24, Remark 8]).
- `Erdos778Proof/StarSucc.lean`: Strategy-stealing proofs for the degree game on `K_{n+1}` and
  `K_{n+2}` for $n \ge 3$ (`not_star_succ1`, `not_star_succ2`, `star_succ_proof`), tracking
  vertex degrees via handshake identities and permutation invariance.
- `Erdos778Proof/Density.lean`: Generic gap-to-lower-density lemma (`count_gap`,
  `density_lowerBound`) deducing lower density $\ge 3/4$ for `Clique(n)` (`clique_density_proof`)
  and $\ge 2/3$ for `Star(n)` (`star_density_proof`).
- `Erdos778Proof/BiasedFour.lean`: The Erdős–Selfridge blocker half of `biased_four`
  (`bob_main`, `es_move_exists`, `biased_four_blocker`). Each four-edge move by Bob contains a
  maximal-value blocker edge minimizing an exponential potential `esPhi` over $k$-cliques with
  $k = 2\lfloor\log_2 n\rfloor + 3$, keeping Alice's clique number strictly below $k$ given an
  abstract builder companion.
- `Erdos778Proof/GebauerNum.lean`: Pure natural-number arithmetic core for Gebauer's
  shrinking-pool recursion (`pool_lower`, `runnable_pow`, `three_P0_ge`, `builder_phases`),
  showing all $P_0(\lfloor\log_2 n\rfloor)$ phases run for $n \ge 2^{96}$ (each completed phase
  adding three clique vertices) and build a clique of size $3 P_0(\lfloor\log_2 n\rfloor) \ge 2\lfloor\log_2 n\rfloor + 3$.
- `Erdos778Proof/GebauerStat.lean`: Phase state machine (`GState`, `StateOK`, `PoolOK`) for the
  nested triangle-attachment builder: clean 4-set selection (`exists_clean`), attach steps
  (`attachT`), degree-growth filtering, and phase transitions (`r1att`, `closeT`, `closeD`).
- `Erdos778Proof/Builder.lean`: Instantiates the blocker contract with the Gebauer builder to
  prove `biased_four_builder` for all $n \ge 2^{96}$ and hence `biased_four_proof`. On each
  four-edge move Bob combines a maximal-value blocker edge with the builder's three-edge
  triangle or candidate-attachment step; when the blocker edge overlaps the builder's three
  edges, it serves both roles and Bob adds a spare free edge (avoiding other eligible candidates
  during attachment) to complete the move.

## Verification

Every proof uses only the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no `sorry`, no `native_decide`, and no custom axioms.

```bash
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Prepared for submission to the [Palomar Registry](https://submit.palomar-registry.org/).

## Authorship and License

Authored and maintained by YEH LI WEI (GitHub: `YeiSimon`), with Lean 4 proof formalization
assistance from Claude Code (Claude Opus 5.5). Licensed under the Apache License, Version 2.0
(see [`LICENSE`](LICENSE)).
