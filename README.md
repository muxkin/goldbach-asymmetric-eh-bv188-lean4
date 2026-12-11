# Asymmetric Chen–Goldbach & Shifted Twin-Prime Formalizations in Lean 4: Conditional $(1 \pm (1 + \varepsilon))$ under Elliott–Halberstam and Unconditional $(1 \pm 1.88)$ via Pure Bombieri–Vinogradov

[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-blue)](./lean-toolchain)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-green.svg)](./LICENSE)
[![Verify Proofs](https://github.com/muxkin/goldbach-asymmetric-eh-bv188-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/muxkin/goldbach-asymmetric-eh-bv188-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25094150.svg)](https://doi.org/10.5281/zenodo.25094150)
[![Community Toolkit: PR #543 Merged](https://img.shields.io/badge/Community_Toolkit-PR_%23543_Merged-8957e5)](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/543)

This repository provides a **self-contained, zero-`sorry`, standard-axioms-only Lean 4.36.0 (`Mathlib` `fc4f59e5`) formalization** of three new results in multiplicative sieve theory towards **Goldbach's Conjecture ($1+1$)** and the **Shifted Twin-Prime Conjecture ($p + 2h = q$)**, accompanied by a self-contained manuscript in [`paper/`](./paper/).

---

## 1. Main Formalized Results (English Overview)

Let $P_2(\eta)$ denote an integer that is either prime or a semiprime $q_1 q_2$ ($q_1, q_2$ prime) satisfying the asymmetric factor ratio bound $q_1 \le q_2^{\eta}$ (so $\eta \to 0^+$ approaches the true prime-plus-prime problem $1 + 1$, whereas classical Chen's theorem $1 + 2$ corresponds to $\eta = 1$).

| Result | Module (`GoldbachAsymmetric/`) | Mathematical Statement | Assumptions | Axioms (`#print axioms`) |
| :--- | :--- | :--- | :--- | :--- |
| **Theorem A1 & A2** (`1 ± (1 + ε)`) | [`ElliottHalberstamGoldbachAndTwinOnePlusEps.lean`](./GoldbachAsymmetric/ElliottHalberstamGoldbachAndTwinOnePlusEps.lean) (4,248 lines) | $\forall \varepsilon > 0$, every sufficiently large even $N$ satisfies $N = p + P_2(\varepsilon)$, and $\forall h \ge 1$, infinitely many primes $p$ satisfy $p + 2h = P_2(\varepsilon)$, with quantitative lower bound $\gg \rho(1/\varepsilon) X / (\log X)^2$. | Standard unweighted `Elliott–Halberstam` (`EH(ϑ)` for all $\vartheta < 1$) | `propext`, `Classical.choice`, `Quot.sound` |
| **Theorem B1 & B2** (`1 ± 1.88`) | [`UnconditionalPureBVGoldbachAndTwin188.lean`](./GoldbachAsymmetric/UnconditionalPureBVGoldbachAndTwin188.lean) (8,537 lines) | Every sufficiently large even $N$ satisfies $N = p + P_2(0.88)$, and $\forall h \ge 1$, infinitely many primes $p$ satisfy $p + 2h = P_2(0.88)$ (plus quantitative $0.887$ lower bounds). | **100% Unconditional** (uses *only* classical 1965 Bombieri–Vinogradov $\vartheta = 1/2$; zero automorphic spectral inputs) | `propext`, `Classical.choice`, `Quot.sound` |
| **Theorem C1** (Exact $\rho$–$\omega$ Duality) | [`DickmanBuchstabExactDuality.lean`](./GoldbachAsymmetric/DickmanBuchstabExactDuality.lean) (626 lines) | Exact delay-ODE identity $\rho(u) = u_F(u+1) - u_f(u+1)$, analytic positivity $\rho(u) > 0$ ($\forall u > -1$), strict monotonicity on $[1, \infty)$, and closed-form cancellation $u_f(1/\alpha) - I_{T_2}(\beta) - I_{T_3}(\alpha,\beta) = \rho(1/\beta - 1) - \rho(1/\alpha - 1) > 0$. | **100% Unconditional** | `propext`, `Classical.choice`, `Quot.sound` |
| **Theorem C2** (5-Tier Multi-Mark Sieve) | [`UnconditionalAsymmetricGoldbachAndTwinReduction.lean`](./GoldbachAsymmetric/UnconditionalAsymmetricGoldbachAndTwinReduction.lean) (1,855 lines, pure `Mathlib`) | Kernel-audited (`decide`) 0/1/2/3-mark rational Buchstab–Chen tables and pointwise combinatorial reduction across 5 distribution tiers (`1 + 1.887`, `1 + 1.884`, `1 + 1.842`, `1 - 1.743`, `1 - 1.725`). | Pure `Mathlib` combinatorial & rational certificate reduction | `propext`, `Classical.choice`, `Quot.sound` |

### Relation to Existing Formalizations and Analytic Literature

- **Conditional $(1 \pm (1 + \varepsilon))$ under pure `EH`**: Prior formalizations on the Open Conjecture Platform established unconditional $1 + 2$ (`Chen1973`), $N^{1/30}$-rough Chen progressions, and $1 + 1.9$ / $1 + 1.8938$ (`subfish-zhou`). Under standard unweighted `EH`, our formalization reaches arbitrary $(1 \pm (1 + \varepsilon))$ for every $\varepsilon > 0$ **without Chen switching or weighted `WEH` hypotheses** (completely avoiding the quantifier trap in literal `WEH` formulations where maximizing truncation scales $y$ vary per modulus).
- **Unconditional $(1 \pm 1.88)$ in Lean 4 vs. Dec 2026 automorphic preprints**:
  - *Among end-to-end Lean 4 formalizations*, $(1 + 1.88)$ surpasses the prior unconditional Lean 4 records $1 + 1.9$ and $1 + 1.8938$ (Wu 2008 formalization, ~621k lines) in 8,537 lines using *pure* 1965 Bombieri–Vinogradov alone (refuting recent claims that pure BV cannot breach $1 + 1.9$), while $(1 - 1.88)$ is the **first unconditional Lean 4 formalization of any exponent $a < 2$ for shifted twin primes**.
  - *In the unformalized paper+script literature*, December 2026 preprints combining Drappeau / Kim–Sarnak($7/64$) automorphic spectral dispersion with numerical Python optimization reach $1 + 1.699998$ (Guo et al., `arXiv:2612.04463`), $1 + 1.70845 / 1 - 1.67293$ (Zhu), and $1 - 1.67440$ (Wei). Those exponents rely on unformalized Kuznetsov–Deshouillers–Iwaniec spectral theory and are strictly separated from our pure-BV unconditional Lean 4 theorems.
- **Official Community Toolkit Adoption**: The two pure-`Mathlib` foundational engines (`GoldbachCircleToolkit.DickmanBuchstabDualityKit` and `GoldbachCircleToolkit.AsymmetricMultiMarkSieveKit`, 437 kernel-replayed constants) have passed deterministic 6-gate cloud CI (`leanchecker` replay & axiom audit) and been **reviewed and merged into `main`** of [`goldbach-proofs-resources/goldbach-grh-circle-toolkit`](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/543) ([PR #543](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/543), commit [`e1ddcf6f5a`](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/commit/e1ddcf6f5ad9ce3e86f8999e02dbf3f69e870293)).

---

## 2. 中文摘要（核心突破与复现说明）

本仓库提供以下三项零 `sorry`、仅依赖 Lean 4 三大标准公理（`propext`, `Classical.choice`, `Quot.sound`）的独立可编译形式化证明：

1. **标准无权 Elliott–Halberstam 猜想下的任意精度非对称哥德巴赫与全偶移位孪生素数 $(1 \pm (1 + \varepsilon))$**（[`ElliottHalberstamGoldbachAndTwinOnePlusEps.lean`](./GoldbachAsymmetric/ElliottHalberstamGoldbachAndTwinOnePlusEps.lean)，4,248 行）：
   - 对任意实数 $\varepsilon > 0$，仅凭标准无权 `EH`（无需加权 `WEH`，彻底避开 `WEH` 逐模选取截断参数导致的量词反例陷阱，亦无需任何切换步骤），通过二阶 Buchstab 积分精确 Dickman 对消恒等式 $\rho(1/\beta - 1) - \rho(1/\alpha - 1) > 0$，一步同时证毕大偶数 $N = p + P_2(\varepsilon)$ 与任意非零偶移位 $p + 2h = P_2(\varepsilon)$（$q_1 \le q_2^\varepsilon$）的无穷多解与定量正密度下界。
2. **100% 无条件纯 1965 Bombieri–Vinogradov 均值下的 $(1 \pm 1.88)$ 端到端形式化定理**（[`UnconditionalPureBVGoldbachAndTwin188.lean`](./GoldbachAsymmetric/UnconditionalPureBVGoldbachAndTwin188.lean)，8,537 行）：
   - **零自守谱假设**（仅用经典 `PrimeBV` $1/2$ 分布水平），利用调和 $1/s$ 网格 14 分箱（$\beta_{\mathrm{cut}} = 468/1000$）、51 行多标记有理线性筛表及有理二次 B 样条切换证书，在 Lean 4.36.0 内核中端到端证毕哥德巴赫 $(1 + 1.88)$ 与全体偶移位孪生 $(1 - 1.88)$。刷新了已有无条件 Lean 4 形式化纪录（`1 + 1.9` 与 62 万行的 `1 + 1.8938`），推翻了“纯 BV 无法突破 `1 + 1.9`”的断言，并填补了移位孪生素数 $a < 2$ 无条件形式化的空白。
3. **纯 `Mathlib` 五档多标记筛法有理核验与精确 Dickman–Buchstab 延迟微分对偶库**（[`DickmanBuchstabExactDuality.lean`](./GoldbachAsymmetric/DickmanBuchstabExactDuality.lean) 626 行 + [`UnconditionalAsymmetricGoldbachAndTwinReduction.lean`](./GoldbachAsymmetric/UnconditionalAsymmetricGoldbachAndTwinReduction.lean) 1,855 行）—— 两个纯 `Mathlib` 引擎模块（`DickmanBuchstabDualityKit` 与 `AsymmetricMultiMarkSieveKit`）已通过云端六道确定性门禁与 `leanchecker` 内核重放审查，**正式合入社区官方工具库 [`goldbach-proofs-resources/goldbach-grh-circle-toolkit` 主干（PR #543）](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/543)**。

---

## 3. Standalone Reproduction (3 Commands)

Requires [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`):

```bash
# 1. Download precompiled Mathlib v4.36.0 (.olean) cache (do NOT run `lake update`)
lake exe cache get

# 2. Compile all proof libraries (63 modules total)
lake build GoldbachAsymmetric

# 3. Audit kernel axioms of all 24 main theorems
python3 scripts/verify_axioms.py
```

Expected output of `python3 scripts/verify_axioms.py`:
```text
PASS: all 24/24 theorems verified clean (only ['Classical.choice', 'Quot.sound', 'propext']).
```

## 4. License & Attribution

Released under **Apache-2.0** ([LICENSE](./LICENSE)). Original contributions live in [`GoldbachAsymmetric/`](./GoldbachAsymmetric/); the minimal `58`-file foundational linear-sieve and Bombieri–Vinogradov dependency slice in [`Conjectures/Goldbach/`](./Conjectures/Goldbach/) is vendored under Apache-2.0 from [`CGandGameEngineLearner/goldbach-proofs@081638175f`](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/081638175f5a4f10f7ed83ee470589d2979a46b6) — see [`ATTRIBUTION.md`](./ATTRIBUTION.md) for full details.
