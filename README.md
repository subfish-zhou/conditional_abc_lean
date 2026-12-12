# 《L-functions and the abc conjecture》的 Lean 4 形式化

论文作者为 Jiamin Li、Jianya Liu 和 Shuai Zhai。工程用 Lean 4 和 Mathlib 验证论文的部分证明，入口是 `AbcLFunctions.lean`。正互素整数三元组、根基数 `rad(abc)`、有理 Frey 曲线和二次扭曲都使用具体定义。`DEPENDENCIES.md` 记录公开项目的复用核查及仍需证明的依赖。

## 当前入口

2026-12-12 新增 `TateLevelFrickeForms.paper_theorem1_3_from_hypotheses`。它从论文假设 1.1、1.2 推出一般 abc。第四次幂三元组归约只用到已验证的平方自由扭转族。该入口使用 PaperLib 的对称幂自守性和强 Hilbert 模性两条外部公理。若另有精确级模性证明 M，`theorem1_3_of_exact_modularity M` 只额外使用对称幂自守性。引理 3.3 关于所有曲线的一致留数下界仍有缺口。[证明范围与复验](reuse/symmetric-power/README.md)

定理 1.3 的入口 `theorem1_3_of_watkins_above_three` 使用论文的假设 1.1、1.2、精确导子级模性，以及引理 3.3 在大导子处的对数下界。有界伴随导子的留数估计已由具体二次扭转和 Sturm 理论证明；§4.2 的 $7/8$ 指数已接入完整的 Heath–Brown 大筛。另有 PaperLib 模性入口，并标出它依赖的上游公理。[逐项核验](FORMALIZATION-STATUS.md) · [定理 1.3 和定理 3.1](AbcLFunctions/MartinWatkinsEuler.lean) · [模性复验](reuse/paperlib/README.md)

以下对应表和说明记录了较早入口。某一数学输入的当前状态以核验表和相应定理签名为准。


## 既有 PaperMain 入口与证明

目标是用论文假设 1.1、1.2 推出 `AbcConjecture`。`PaperMain.lean` 的主入口为 `AbcLFunctions.theorem1_3_of_newforms_and_symmetric_powers`。除两条论文假设外，还需为全部有理椭圆曲线提供导子级模性 `hMod` 和逐曲线的 `CurveAdjointMultiplierInput`，并为非整 $j$ 且对称平方导子 $Q\ge142$ 的 Frey 曲线提供 `CurveFourthPowerInput`。`Audit.lean` 打印完整类型。

- **两种求和顺序。** `SeriesOverlap.lean` 从局部多项式和卷积系数给出绝对可和主控，证明在 $\Re s\ge17,\Re w\ge3$ 的公共区域可以换序，并将原式 (1.2) 的正负扭曲平均接到 (2.10)。`CharacterSeriesOverlap.lean` 将这条等式推广到任意第二个系数特征 $\xi$，椭圆列用了剔除坏素数的真实曲线系数及有限修正的 Dirichlet 扭曲。
- **两条反射的范围。** `CharacterRowReflection.lean` 把所有 $\psi,\xi$ 的实际列接到固定模数的原始 Jacobi 行和 $w$ 反射矩阵。`EllipticSectorProjection.lean` 恢复原文的符号与平方类投影。对任意 $\xi$，`CharacterTwistIdentification.lean` 将系数和局部修正同时识别为真实的 $\kappa d$ 扭曲。`CharacterFirstMatrix.lean` 对有限类求 Fourier 变换，建立另一条矩阵反射的解析性和条带增长。`CharacterFamilyClassData.lean` 将真实两特征向量在右象限、椭圆列管域、Dirichlet 行管域粘合，经 Bochner 延拓成全空间多项式增长的去极点整向量。`SectorCharacterAssembly.lean` 用特征正交性恢复带正负号的实际逐类延拓。
- **留数与伴随函数。** `SectorResidueOverlap.lean` 在远右半平面证明 (3.9) 的类数因子。`PrimitiveResidueOverlap.lean` 从双级数构造非分歧对称平方乘积的亚纯延拓。`ActualRankinSquareBound.lean` 和 `ActualRankinSquareEuler.lean` 用附着尖点形式的 Fourier 系数平方和估计证明 $s=1$ 的留数为零。给定被剔除素数处的局部因子及逆根单位圆盘界，恢复后的伴随乘积在 $\Re s>0$ 有全纯延拓。`AdjointAxisAssembly.lean` 在中心附近给出各类留数。
- **Watkins 估计。** 在非整 $j$ 的大导子 Frey 曲线上，`WatkinsEulerFourthPower.lean` 从给定的二次、四次对称幂局部数据推出辅助 Euler 乘积的对数导数符号。`WatkinsHadamard.lean` 从完成函数的一阶圆盘增长界控制三重零点的贡献。结合反射与 Gamma 因子估计，`WatkinsFourthPower.lean` 得到所需的实零点自由区间，进而有统一常数 $c>0$ 使 $L(1)\ge c/\log Q$。唯一整 $j$ 的三元组 $(1,1,2)$ 由中心值正性处理。原版显式常数 $0.033$ 的估计保留单独的前提。
- **正性与小导子。** `AdjointPositivity.lean` 利用非负 Dirichlet 系数和 $\zeta(-2)=0$ 推出 $L(1)>0$。若 $L(1)=0$，整延拓的 $\zeta L$ 由首系数为一及 Mathlib 的正性定理在 $-2$ 取正值，矛盾。`AdjointSmallLower.lean` 用 $x e^{-x}$ 平滑，取 $X=4^j$。第 $n=X$ 项的系数至少为 $1/2$。当 $1\le Q\le142$ 时，移到 $\Re z=-1/2$ 的误差一致为 $O(X^{-1/2})$，选择一个固定的 $j$ 即得所有小导子的统一正下界。这条证明绕开 Frey 奇坏素数的伴随导子平方整除。
- **Frey 算术与 BSD 对象。** `FreyGeometricTamagawa.lean` 在每个完备局部域上取点群指标 $[E(\mathbf Q_p):E_0(\mathbf Q_p)]$，证明最小判别式以外该指标等于一，在支撑上它至多等于 $v_p(\Delta_{\min})$，并与 TauCeti 的全局 Tamagawa 乘积相等。`FreyMinimalModel.lean` 将判别式接到最小判别式理想，并证明实周期积分与选取的全局最小方程无关。`RationalBSDGroups.lean` 定义有理点挠群和在实位及所有 $p$ 进位局部平凡的连续 1-上循环模全局余边界所得的 Sha 群。新入口的 BSD 公式直接使用两群的自然数基数。
- **导子。** `FreyConductorPadic.lean` 比较同一模 8 奇数类并拼合各奇素数的 Ogg 指数。`SectorConductorRatio.lean` 比较同一局部平方类的扭曲导子比。给定计算椭圆导子指数的局部 Artin 作用及对称平方指数的整性，`CurveArtinConductors.lean` 构造 $Q$ 并证明 $Q\mid N^2$。`FourthPowerConductor.lean` 逐层比较同一分歧群在四次和二次对称幂上的不变子空间余维，证明四次幂的局部 Artin 指数至多为二次幂的两倍。将局部指数识别为对应的导子赋值后得到 $Q_4\mid Q^2$。

## 与原文的对应

| 原文 | Lean 模块 | 机器检查的内容 |
| --- | --- | --- |
| §2.1–§2.3 | `LocalFactors.lean`、`DirichletCharacterFE.lean`、`DirichletSector.lean`、`DirichletReflectionMatrix.lean`、`Continuation.lean` | 局部修正系数互反，Dirichlet 函数的原始函数方程及剔除欧拉因子的变换，逐项的 $w$ 反射与有限特征重组，以及四次反射的区域覆盖与解析粘合 |
| (2.9)–(2.11) | `RamifiedGoodTwist.lean`、`DirichletRearrangement.lean`、`BivariateEulerMatch.lean`、`GlobalEulerMatch.lean`、`FirstReflection.lean` | 证明未剔除好素数处扭曲欧拉多项式的 Jacobi 系数公式，覆盖分歧情形。逐个素数匹配两种形式幂级数的系数，再证明带 Jacobi 符号的全局列乘积等于实际 $w$ 行系数。从绝对可和性推出求和重排，从扭曲的一变量函数方程推导 $s$ 反射的逐项等式 |
| (2.10) 的收敛区域 | `DirichletRowGrowth.lean` | 给出两种局部修正乘积的条带上界。对导子至多为 $Qn$ 的原始二次特征，证明去极点的 $w$ 行在 $s$ 的远右半平面与任意 $w$ 竖条的紧部分上正规收敛，覆盖 $w=1$ |
| (2.9) 与 (2.10) 的实际系数 | `CorrectionColumn.lean`、`TwistPrimeExpansion.lean`、`ActualColumnAssembly.lean` | 识别实际不完全扭曲级数和有限修正 Dirichlet 系数，验证好奇素数处归一化素幂展开。在未剔除素处好约化的条件下，匹配实际扭曲卷积和实际行系数，覆盖两种扭曲符号 |
| §2.3 的 $s$ 反射 | `EllipticReflection.lean` | 从完成的 Hasse–Weil 函数方程和扭曲导子公式推出逐项反射，写出实际剔除欧拉因子与 Gamma 因子的比值 |
| (1.2)、(2.2)、命题 2.3 | `DoubleDirichlet.lean`、`InitialSeries.lean`、`InitialTube.lean`、`SeriesReality.lean` | 扭曲索引和具体项，从真实系数推出整个远右管域上的统一绝对可和主控量，由紧条带统一扭曲界证明初始区域的联合全纯性和中心线远右展开。两个符号平均时保持同一 Lindelöf 常数 |
| 引理 3.2、(3.3)、(3.14) | `AnalyticCoefficients.lean`、`LocalWeights.lean` | 用 Satake 系数证明中心修正系数的平方和恒等式、正性及 `τ(m)^5` 上界，以及除数卷积 |
| 引理 3.3、(3.7)–(3.10) | `CentralSlice.lean`、`ResidueFormula.lean`、`ResidueEstimate.lean`、`WatkinsCalculation.lean`、`EulerBounds.lean` | 对称平方局部因子，Dirichlet 主特征的留数及逐项取极限，交叉极因子的留数组合，根数平均。从零点自由区、平滑恒等式及误差界推出 Watkins 的显式下界，再推导导子统一下界 |
| §3.3、定理 3.1 | `MomentCutoff.lean`、`MellinInversion.lean`、`CentralStrip.lean`、`ContourShift.lean`、`ContourDecay.lean`、`LocalEuler.lean`、`MellinEstimate.lean`、`Main.lean` | 构造并归一化光滑截断，从绝对收敛区域作 Mellin 反演并跨过简单极点。由有限阶增长、假设 1.2 和右边界绝对收敛推出移线所需的竖条多项式界 |
| (3.5)、(3.11)、定理 3.1 | `MomentMass.lean`、`DivisorMajorant.lean`、`TwistExtraction.lean` | 带权和上界，从一阶矩选出统一常数下的小扭曲 |
| 命题 3.5、(3.16) | `RankinSelberg.lean` | 临界线中心处的 Laurent 比较。给定 zeta 界、级数乘积关系和外侧边界估计后，用三线定理及最大模原理完成双向传递 |
| 定理 4.1、(4.3)、主定理 1.3 | `FreyConductor.lean`、`FreyTate.lean`、`ArtinTwist.lean`、`FreyGeometry.lean`、`FreyPeriod.lean`、`FreyReduction.lean`、`Main.lean` | 奇素数局部约化和 Tate 判据，Artin 指数的扭曲不等式，最小整数判别式上界，局部 Tamagawa 界到全局乘积界，Frey 实周期积分，以及 BSD 与 Goldfeld–Szpiro 的指数推导 |

## 既有 PaperMain 入口的前提

`ModularAdditivePrimes.lean` 证明在 $p^2\mid N$ 处，平凡特征新形式的 $a_p$ 和曲线的 $a_p$ 都为零。模性分支仍需在每条曲线的 Tate 导子级 $N$ 上构造正规化权二平凡特征新形式，并验证好约化和乘法约化素数处的系数匹配。`ModularNewformAttachment.lean` 由逐素数匹配、Hecke 递推和互素乘性给出全部系数，再证明 Fricke 本征关系。附着的唯一性见 `ModularAttachmentUnique.lean`。

`FrickeTwistTheorem.lean` 构造二次特征平移和，通过中心消失阶的奇偶比较计算互素二次扭曲的根数。由此构造两条反射、逐平方类延拓、实际 $Z_E$ 及中心有限阶。

伴随分支在 $\Re s>0$ 全纯后，`AdjointReflectionExtension.lean` 利用 $0<\Re s<1$ 上的函数方程拼出整延拓。双级数的增长给出右半条带的多项式界，两组 Gamma 比值控制左半条带，得到所需的整条带增长。`AdjointResidueReflection.lean` 证明三个反射在实际留数直线上的作用是标量。`AdjointFiniteMultiplier.lean` 将整条重叠带的函数方程归结为左半条带上的一个等式，比较这个标量、有限个 Euler 删因子及规定的导子和 Gamma 因子。主入口仍需为每条曲线建立这条乘子等式，识别被剔除素数处的局部因子和 Artin 导子。对于 $Q\ge142$ 且 $j$ 非整的 Frey 曲线，还须构造四次对称幂的整函数，验证其 Euler 乘积和局部迹公式，并构造满足反射与圆盘增长界的辅助完成函数；其解析导子须与同一局部分歧作用计算的四次幂导子相符。

§4.2 的 `FreyBoundaryInterpolation.lean` 对 Frey 家族作三线插值，从论文所用左右边界估计推出 $\theta=7/8,1/2$，给出 $11/4+\varepsilon$ 与 $2+\varepsilon$ 两个高度指数。Heath–Brown 二次大筛、GRH 下的右边界及导子一致的左边界还未证成。备注 4.2 的平均 Sha 推导与所需的额外输入见本次核验。

## 编译与公理检查

`lean-toolchain` 和 `lake-manifest.json` 固定 Lean 4.36.0 与 Mathlib 的提交。解压后进入含 `lakefile.toml` 的目录。在依赖首次安装时，可用 Mathlib 的缓存命令下载已编译依赖。

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --verbose AbcLFunctions.PaperMain
```

`reuse/` 提供公开 Lean 项目的固定提交源码及本论文的适配。默认入口会构建项目证明和所导入的 Hasse、Bochner、Tate、Jacobi/高斯和以及 Fricke 源码。运行 `lake env python reuse/check_modular_l.py` 和 `lake env python reuse/check_dirichlet_arithmetic.py` 可分别复核 Fricke 函数方程及实际 Dirichlet 矩阵适配。其余复用入口见 `DEPENDENCIES.md`。

`Audit.lean` 同时打印主定理签名和关键引理使用的公理。此版通过固定 Mathlib 缓存与本项目的 Lake 构建检查，未从源码重建整个 Mathlib。`propext`、`Classical.choice` 和 `Quot.sound` 是公理审计列出的 Lean 基础公理。签名中的辅助结果仍需另行证明。

压缩包中的 `lake-build.out` 是本次默认构建日志，`audit.out` 包含定理签名与公理输出。模块重放从该模块已编译的导入环境开始。
