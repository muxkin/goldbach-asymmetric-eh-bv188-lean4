# Attribution & Upstream Provenance

All code in this repository is licensed under the **Apache License, Version 2.0** ([LICENSE](./LICENSE)).

## 1. Original Contributions (`GoldbachAsymmetric/`)

The following four Lean 4.36.0 modules (`15,266` lines total, `0 sorry`, standard Lean 4 axioms `{"propext", "Classical.choice", "Quot.sound"}` only) are original contributions authored by **keqing (`@muxkin`)** in December 2026 (with AI proof-engineering assistance via Antigravity):

1. `GoldbachAsymmetric/DickmanBuchstabExactDuality.lean` (626 lines) — Exact continuous Dickman–Buchstab delay-ODE duality `ρ(u) = u_F(u+1) - u_f(u+1)`, moving-window positivity `ρ(u) > 0` for all `u > -1`, strict monotonicity on `[1, ∞)`, `lim_{u→∞} ρ(u) = 0`, and closed-form three-term two-stage Buchstab integral cancellation `u_f(1/α) - I_{T_2}(β) - I_{T_3}(α, β) = ρ(1/β - 1) - ρ(1/α - 1) > 0`.
2. `GoldbachAsymmetric/ElliottHalberstamGoldbachAndTwinOnePlusEps.lean` (4,248 lines) — End-to-end formalization proving that the standard unweighted Elliott–Halberstam conjecture implies arbitrary-precision asymmetric binary Goldbach `1 + (1 + ε)` and arbitrary-even-shift twin primes `1 - (1 + ε)` for every `ε > 0`, with explicit quantitative lower bounds proportional to `ρ(1/ε) · X / (log X)^2`.
3. `GoldbachAsymmetric/UnconditionalPureBVGoldbachAndTwin188.lean` (8,537 lines) — End-to-end unconditional formalization proving binary Goldbach `1 + 1.88` (and `1 + 1.887`) and shifted twin primes `1 - 1.88` (and `1 - 1.887` for every `h ≥ 1`) purely from the classical 1965 Bombieri–Vinogradov theorem (level `1/2`, zero automorphic spectral hypotheses), via 14-bin harmonic `1/s` discretization (`β_cut = 468/1000`), a 51-row multi-mark rational Buchstab–Chen table, and a rational quadratic B-spline switching certificate.
4. `GoldbachAsymmetric/UnconditionalAsymmetricGoldbachAndTwinReduction.lean` (1,855 lines, pure `Mathlib`) — General 0/1/2/3-mark rational Buchstab–Chen weight verifier (`decide`-audited across 5 distribution tiers) and pointwise combinatorial reduction framework.

## 2. Vendored Upstream Support Slice (`Conjectures/Goldbach/`)

To ensure this repository compiles **100% standalone** via `lake exe cache get && lake build` without requiring an external 600 MB monorepo checkout, `Conjectures/Goldbach/` vendors the minimal `58`-file transitive dependency slice (foundational BJS linear-sieve bounds, shifted-prime Bombieri–Vinogradov theorem, Mertens product asymptotics, and `Chen1973` / `ChenProgressionsNThirtieth` base infrastructure) verbatim from the Apache-2.0 upstream repository:

- **Upstream Repository**: [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs)
- **Pinned Commit SHA**: `081638175f5a4f10f7ed83ee470589d2979a46b6`
- **License**: Apache-2.0

Full credit for all foundational modules under `Conjectures/Goldbach/` belongs to the contributors of `CGandGameEngineLearner/goldbach-proofs` (including the BJS linear sieve, Bombieri–Vinogradov, and Chen `1 + 2` formalization authors).
