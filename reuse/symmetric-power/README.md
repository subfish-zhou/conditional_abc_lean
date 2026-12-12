# 引理 3.3 的留数与定理 1.3

取 `N = curveAlgorithmicConductor E`，`κ = F.incompleteAdjointResidue E`。在给定精确导子级模形式附着 `F : TateLevelFrickeForms` 时，`residue_lower_with_squarefree_conductor_twist` 对**所有可二次扭到平方自由导子**的曲线给出原文 (3.7) 的完整指数范围。对每个 δ > 0，存在同一个 c > 0，对这个族中的所有 E 有 κ ≥ c N⁻ᵟ。[定理签名](SquarefreeResidue.lean)

## Frey 曲线与主定理

对正本原三元组 a+b=c，存在平方自由导子的二次扭转当且仅当 16 整除 abc。充分性只需要 1 和 −1 两个扭转参数。对偶数项平移三根并选符号后，Tau Ceti 的整模型满足 A ≡ −1 (mod 4) 且 16 ∣ B，所以曲线半稳定。必要性使用 Frey 曲线的 2 进 j 赋值 8−2v₂(abc)。当 v₂(abc) 为 1、2、3 时，每个非零扭转的导子均被 4 整除。[精确判据](../../AbcLFunctions/FreySemistableResidue.lean)

原文通过所有椭圆曲线的引理 3.3 和定理 3.1 推出定理 1.3。这里另证一般 abc 只需要变换后的三元组 (a⁴,c⁴−a⁴,c⁴)。其三项之积被 16 整除。由 c⁴−a⁴=b(c+a)(c²+a²)，新根基 R′ 满足 R′ ≤ 4c³R。在变换后的三元组上用 η=ε/(4+3ε)，即得一般三元组的指数 1+ε。[三元组归约](../../AbcLFunctions/FreyFourthPowerReduction.lean)

已有精确导子级模性证明 `M : ConductorLevelModularity` 时，`residue_lower_with_squarefree_conductor_twist_of_modularity F M` 给出上述族的留数估计。`theorem1_3_of_exact_modularity M` 自动选取相应的 F，其余显式参数只有原文假设 1.1 和 1.2。这两个入口的公理清单中只有一项额外的文献输入，即对称幂自守性。

`paper_theorem1_3_from_hypotheses` 直接使用 PaperLib 已有的精确级新形式，通过本工程已有的 `ofConductorLevelModularity` 取得 F。其签名只有论文假设 1.1、1.2，另计上游的强 Hilbert 模性公理。[两个主定理入口](SquarefreeResidue.lean) · [公理清单](verification.out)

## 一般曲线

设 $N$ 为曲线导子，$D=1+\omega(2N)$，$T=4+\log N$。在给定论文所需的精确导子级附着 `F : TateLevelFrickeForms` 时，以下常数与有理椭圆曲线 $E$ 无关，结论包含复乘情形。

- 对实际双 Dirichlet 级数在 $w=1$ 的留数，已证 $\kappa_E\ge c/(D N^{36/5})$。移到 $\Re s=-3/4$ 后误差为 $O(N^{18}X^{-3/4})$，奇平方项贡献 $\gg\sqrt X$。取 $\sqrt X\asymp N^{36/5}$ 得到伴随值下界，再乘上坏素数处的实际密度。这给出式 (3.7) 对每个 $\delta>36/5$ 的统一估计。[移线与平衡](../../AbcLFunctions/IncompleteResiduePower.lean) · [实际留数](../../AbcLFunctions/ResidueEulerLoss.lean)
- 存在 $K\ge1$、$c>0$，令 $r=1/(KT^5)$。每条曲线或者满足 $\kappa_E\ge c/(DT^5)$，或者其不完全伴随函数在 $[1-r,1)$ 有一个实单零点 $\beta$。后一情形中，$\beta$ 是复闭圆盘 $|s-1|\le r$ 内唯一的零点，且 $(1-\beta)/(8D)\le\kappa_E\le KT^4(1-\beta)$。这两个分支允许重叠。证明在圆盘上除去一个零点，用最大模原理控制差商，并在 $1+r$ 使用 Euler 积的下界。[零点与留数的双侧估计](../../AbcLFunctions/AdjointExceptionalZero.lean)

一般曲线的任意小幂下界仍待证明。Google 的 `hoffstein_conductor_zero_free` 要求输入辅助正 Dirichlet 级数的含导子显式公式不等式。其一般级对称幂自守性定理给出与级互素的系数匹配；工程使用的指定完整数据等式另要求平方自由级。Watkins 引理 3.4 陈述了一般椭圆曲线所需的经典下界。[Hoffstein–Ramakrishnan 接口](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/NumberTheory/LFunctions/HoffsteinLandauPos.lean) · [对称幂自守性签名](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/NumberTheory/ModularForms/SymmetricPowerAutomorphy.lean#L88) · [Watkins 原文](https://arxiv.org/abs/math/0408126)

### 与完整均方留数的关系

在任意曲线族上，若存在固定常数 $u>0$、$C>0$、$b\ge0$，使每条曲线的不完全四次对称幂在以 $2$ 为中心、半径为 $e^u$ 的闭圆盘上有全纯延拓，且在边界有 $|L_4^S(s)|\le C N^b$，则该族满足 (3.7) 的全部正指数。证明将内圆置于绝对收敛半平面，用三圆定理控制半径为 $1$ 的圆，再接入四次对称幂正性估计。推出一般曲线情形还须验证相应的解析输入，复乘情形还涉及四次对称幂在 $1$ 处可能有极点。[圆盘定理](../../AbcLFunctions/FourthPowerDisc.lean)

对任意导子级附着 `F : TateLevelFrickeForms`，取完整 Fourier 系数平方级数
`D_E(s) = ∑ |a_n|²/n^(s+1)`，其中 `a_n = E.LFunction n`。记 `M=2N`。Lean 已验证从右半平面取极限所得的留数为

$$
R_E=\lim_{s\to1,\ \Re s>1}(s-1)D_E(s)
=\frac{\kappa_E}{\zeta^{(M)}(2)}\prod_{p\mid M} B_p.
$$

坏处的因子为 `B_p = (1-a_p²/p²)⁻¹`，其中 `a_p = 0, 1, -1`。当 2 是好素数时，`B₂ = 12/(9-a₂²) ≤ 12/5`。使用各坏处的精确因子，所有曲线共用比较常数

$$
\frac{\kappa_E}{\zeta(2)}\le R_E\le \frac95\zeta(2)\,\kappa_E .
$$

对附着形式在高度 y 的水平线均方使用 Mathlib 的 Parseval 与 Mellin 定理，权二的系数为 `Γ(s+1)/(4π)^(s+1)`。因此该 Mellin 变换的右极限留数为 `R_E/(16π²)`。这使 (3.7) 对一般曲线的解析缺口可以直接表述为对这一完整积分留数的一致下界。[局部计算](../../AbcLFunctions/FullRankinLocal.lean) · [全局公式和双向比较](../../AbcLFunctions/FullRankinResidue.lean) · [Parseval–Mellin 归一化](../../AbcLFunctions/FullRankinMellin.lean)

记 k=ω(2N)，即 2N 的不同素因子数。给定完整对称平方函数与好处 Euler 积的匹配，以及坏处至多三个模长不超过 1 的逆根，Lean 证明了 κ ≥ |L(1,Sym² E)|/(1+k)⁴。这个因子包括局部密度。对 k 个不同的整数 n ≥ 2，将它们排序并与 2,…,k+1 比较，就有 ∏(1−1/n) ≥ 1/(k+1)。在 Q≥142 且可应用 Watkins 引理 3.4 的曲线上，得到 κ ≥ 0.033/((1+k)⁴ log Q)。另有只以 F 为输入的全体曲线共同下界 κ ≥ c/(N^(36/5)(1+k))。[显式删因子与全族下界](../../AbcLFunctions/ResidueEulerLoss.lean) · [Watkins 引理 3.4](https://arxiv.org/pdf/math/0408126#page=8)

**剩余缺口为引理 3.3 在一般曲线上的任意小幂一致下界。** 平方自由级的四次对称幂公式提供一致的对数导数估计。PaperLib 的一般级定理只在与级互素的指标匹配系数，其签名中把完整解析数据指定为显式记录仍要求平方自由级。一般级的导子、局部因子及极点控制仍需另外证明。复乘情形的四次对称幂可有极点，Watkins 原文 §3.2 用 Hecke L 函数单独处理。当前一般形式的定理 3.1 也仍需这一族估计。[一般级定理](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/NumberTheory/ModularForms/SymmetricPowerAutomorphy.lean#L88) · [平方自由特化](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/NumberTheory/ModularForms/SymmetricPowerPillar.lean#L459)

对一般级的非复乘族，一个足够的待证估计是：每个 η>0 有全族共同的 Dη>0，使实际不完全四次对称幂在 1+N⁻η 的模至多为 Dη N^(η/2)。工程已形式化从这一处函数值推到 (3.7) 的步骤。也可以直接对整个曲线族证明，对每个 ε>0 存在 bε>0，使实际不完全伴随函数在 [1−bε N⁻ε,1) 无实零点；这一入口包括复乘曲线。[四次幂估计的精确签名](../../AbcLFunctions/IncompleteFourthMoment.lean) · [实零点入口](../../AbcLFunctions/IncompleteAdjointWatkins.lean)

## 内核与复验

Lean 4.36.0，Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。默认 ABC 构建包含 Frey 判据、四次幂归约和显式删因子。以下独立命令另外检查上游对称幂的证明并打印留数和主定理的公理依赖。在 ABC 工程根目录执行。

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env python reuse/symmetric-power/check_fourth.py --export squarefree-full.ndjson
```

脚本校验附带上游证明的 SHA-256，用 Lean 检查其声明，再调用官方 `leanchecker`。指定 `--export` 会导出含传递依赖的完整证明并从空环境重放。默认构建复用了已编译的依赖。上游证明亦可用 `--native-lib` 从原生模块重新生成。[复验脚本](check_fourth.py) · [核验记录](verification.out)

这次合并导出包含八个声明及其传递依赖，大小为 1,530,752,820 字节，SHA-256 为 `903798de19cc3f24a5883cc41a902109d358ccf36145a9ed5c019b2033b0821c`。未压缩的上游证明导入数据为 107,401,807 字节，SHA-256 为 `22db23177e03d6cee4813de1eb7b0faaf99216fed1b5caf252be6a9c003753a7`。

默认工程中上述三个模块的受审声明只列出 `propext`、`Classical.choice`、`Quot.sound`。PaperLib 的两项外部声明分别是 `newform_symmPower_automorphy.megatheoremAx` 和 `exists_finset_j_not_isStronglyHilbertModular_of_isTotallyReal.megatheoremAx`。前者供应对称幂解析性质，后者用于取得原生新形式。[原生四次对称幂估计](NativeSquarefreeFourth.lean) · [新形式与实际曲线的接口](NativeSquarefreeAtConductor.lean)
