# 主定理依赖与验收

2026-12-12 的留数入口复用了 Google PaperLib 提交 `73c76b4b` 的平方自由级四次对称幂公式。接受独立精确级模性证明 M 的留数与主定理，公理清单只额外列出 `newform_symmPower_automorphy.megatheoremAx`。使用上游新形式存在定理的 `paper_theorem1_3_from_hypotheses` 另用强 Hilbert 模性公理。一般级的完整 Watkins 估计仍关系到原文引理 3.3 及定理 3.1。新的定理 1.3 通过四次幂三元组归约完成。[范围与复验](reuse/symmetric-power/README.md) · [上游公式](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/NumberTheory/ModularForms/SymmetricPowerPillar.lean)

2026-12-12 核查了三处与精确导子级模性直接相关的公共源码。PaperLib 提交 `6fbdced1` 的 `isModular_at_conductor` 仍调用以 `megatheorem` 声明的强 Hilbert 模性。Tau Ceti 提交 `353e0ce1` 的 `IsNewformOf.level_eq` 比较两个已有附着。Meta Atlas 的 `IsModularModelOfExactConductorLevel` 要求平方自由级与判别式有相同素支集，Fourier 系数条件限于级外好素数。本工程证明了这个数值级在半稳定整数模型上等于 Tate 导子，还用 Tau Ceti 的 Atkin–Lehner 定理在一般曲线上恢复候选级的截断指数。[PaperLib 定理](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/NumberTheory/ModularityLifting/EllipticModularityCorollaries.lean#L544) · [Tau Ceti 附着](https://github.com/TauCetiProject/TauCeti/blob/353e0ce12817fafcc7c0cdee869693e3bc938603/TauCeti/AlgebraicGeometry/EllipticCurve/Modularity/Newform.lean) · [FLT 原始模性谓词](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_Modularity.lean#L85) · [Atlas 定义](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/AlgebraicGeometry/EllipticCurve/ModularModelConductor.lean) · [本地证明](AbcLFunctions/ModularLevelRecovery.lean)

2026-12-11 核查的上游结果及适用范围如下。

- `openai/math` 的 `heathBrown_quadratic_large_sieve` 有完整的行列尺度和复系数量词。255 个源码文件已移植到本工程，§4.2 的 $7/8$ 入口已通过本地公理审计。[移植及版本](reuse/ostmann/README.md) · [应用](AbcLFunctions/FreyHeathBrownVerified.lean)
- Google PaperLib 的 `isModular_at_conductor` 匹配本工程所需的精确导子级以及所有 Fourier 系数。其证明引用上游声明的强 Hilbert 模性公理。Tau Ceti 提交 `012350b5bfd4ca782f9615a05268d708bc6d45c1` 的 `level_eq_and_coe_eq` 以两个已有附着为前提并比较级和形式。[PaperLib 独立复验](reuse/paperlib/README.md) · [Tau Ceti 的定理](https://github.com/TauCetiProject/TauCeti/blob/012350b5bfd4ca782f9615a05268d708bc6d45c1/TauCeti/AlgebraicGeometry/EllipticCurve/Modularity/Newform.lean)
- Watkins 引理 3.4 给出所有有理椭圆曲线在 $N'\ge142$ 时的完整对称平方值下界。所查公开源码中，`PrimeNumberTheoremAnd/HoffsteinLockhart.lean` 处理黎曼 ζ 函数，`KN-scratch/Challenge.lean` 将合适二次扭转的非消失作为前提。此次检索尚未找到可实例化 `WatkinsLowerAboveThree` 的 Lean 证明。[Watkins §3.3](https://arxiv.org/pdf/math/0408126#page=8) · [ζ 函数源码](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/471f10c8164d59ed782680c5cd5d884e632e43c9/PrimeNumberTheoremAnd/HoffsteinLockhart.lean) · [二次扭转候选](https://github.com/loefflerd/KN-scratch)
- 固定版 Mathlib 的 `WienerIkehara.tendsto_sum_range_div` 已接到本文的实际 Fourier 系数。尖点形式的平方和界给出加权部分和的线性上界，不完全伴随延拓给出 Tauber 定理所需的消极点延拓。该结果识别逐曲线的普通平均与留数。定理 1.3 仍需要无界 Frey 族上对所有曲线共同的下界常数。[Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/WienerIkehara.lean#L693) · [本地应用](AbcLFunctions/RankinSquareMean.lean)
- Tau Ceti 的 `tendsto_sub_one_mul_setIntegral_norm_sq_mul_im` 将固定形式的 Rankin–Selberg 积分留数识别为按级指标归一化的 Petersson 内积。该签名没有随级变化的内积下界。其路线图的 `EffectiveClassNumbers/Suggested.lean` 将带惯性与单值算子的全局对称平方比较列为待办。本轮另在 GitHub 的 Lean 代码索引中检索了 Hoffstein、Gelbart、四次对称幂和 Watkins 等名称，核对候选签名后，仍未找到可直接填入大导子估计的定理。检索范围受公开索引覆盖所限。[Tau Ceti 积分留数公式](https://github.com/TauCetiProject/TauCeti/blob/ff03764bb30947cf303f11e662e1510aaf8e73ec/TauCeti/NumberTheory/ModularForms/Petersson/RankinSelberg.lean#L557) · [路线图](https://github.com/TauCetiProject/TauCetiRoadmap/blob/d2ef35186625b8a2f0ffbd2785c75875396aec9e/TauCetiRoadmap/EffectiveClassNumbers/Suggested.lean)

Google 的年份仓库与公共库 PaperLib 分开发布。在 2004 和 2006 两个年份仓库的完整 Git 树中，分别检索 Watkins 的原始编号 `0408126` 和 Martin–Watkins 的 `0604095`，未发现对应路径。两个目录的查询均返回 `truncated=false`。这项核查限于这两篇论文的源码路径。[2004 源码树](https://api.github.com/repos/google-deepmind/formal-papers-2004/git/trees/c79c569bbc96c1c8c865d10448153b2eb6c2d4bb?recursive=1) · [2006 源码树](https://api.github.com/repos/google-deepmind/formal-papers-2006/git/trees/156c85db4f7051091ee78f02ad23bcf4b8cdd504?recursive=1)

本文件保留原有 `PaperMain` 入口的依赖分析。新增入口及各项未决输入以 [本次形式化核验](FORMALIZATION-STATUS.md) 和 `Audit.lean` 打印的定理签名为准。

论文目标是在实际曲线上仅由 Hypotheses 1.1、1.2 推出 abc。`Audit.lean` 打印 `theorem1_3_of_newforms_and_symmetric_powers` 的签名；下表说明签名中额外数学输入的用途。

| 原文位置 | 此版已证 | 仍需证明 |
| --- | --- | --- |
| 椭圆曲线及假设 1.1 | 对导子级的平凡特征新形式，加性素数处由 $p^2\mid N$ 推出新形式和曲线的系数均为零。由其余素数处的匹配推出全部系数、Fricke 本征关系、整延拓和扭曲增长。对实际 Sha 及有理挠群，非零中心值处的 BSD 等式推出两群有限 | 为每条有理椭圆曲线构造该级的平凡特征新形式，验证好约化与乘法约化素数处的系数 |
| 引理 2.1 的行展开 | 由二次特征平移和及中心消失阶计算互素扭曲根数；据此证明两条反射、三片管域的解析粘合及各平方类的全局延拓 | 依赖第一行的精确导子级模性 |
| 引理 3.3 的中心留数 | 系数平方和估计消除 $s=1$ 的可能极点。在指定局部因子后构造 $\Re s>0$ 上的伴随函数。从重叠带方程拼出整延拓，恢复 Euler 乘积、条带增长及 (3.7)、(3.9) 的中心轴值 | 在被剔除素数处与实际曲线的局部数据相容，并把留数直线上实际三次反射的标量与规定导子、Gamma 比及坏因子比相匹配 |
| Watkins 及小导子 | 对称幂 Euler 迹给出对数导数符号。结合辅助完成函数的反射和一阶圆盘增长排除 Watkins 区间中的实零点，处理 $Q\ge142$ 且 $j$ 非整的 Frey 曲线。小导子用移线，整 $j$ 的唯一例外用正性。局部 Artin 指数比较给出 $Q\mid N^2$，同一分歧过滤上的二次、四次幂指数比较给出 $Q_4\mid Q^2$ | 构造曲线的局部 Artin 作用，在上述大导子家族识别四次幂局部导子指数、Euler 因子及其乘积，证明四次幂整性与辅助完成函数的整性、反射和圆盘增长界 |
| §4.1 | 所取最小判别式与最小模型相符，最小微分的积分在全局最小模型间相等。实际 Tamagawa 乘积与各局部点群指标相符。对全体曲线，可容许扭曲在同一局部平方类中的算法导子比和删去的欧拉因子已识别 | 新入口里 Frey 算术估计由 Lean 构造；其解析解释仍依赖第一行的导子级模性输入 |
| Remark 4.2、§4.2 | Frey 家族的三线插值，以及从给定的左右边界得到 (4.2) 的 $7/8,1/2$ 和 (4.3) 的 $11/4+\varepsilon,2+\varepsilon$ 指数 | 平均 Sha 假设版本以及产生 $7/8,1/2$ 两个具体值的大筛与边界估计 |
| 命题 3.5 | `ActualRankinSelberg.lean` 定义实际的 $R_E$，证明右半平面的乘积公式 (3.15)，以及正则化商在中心线的全纯性和 (3.16) 的中心导数公式 | 将定量的逆 $\zeta$ 界和导子一致的外边界估计接入 `RankinSelberg.proposition3_5` |

## 主入口的额外输入及其用途

- **模性。** 在 Tate 导子级 $N$，`newformsAtAllPrimesOfNonadditive` 将 $p^2\nmid N$ 处的系数匹配扩展到所有素数。在 $p^2\mid N$ 处，Tate 算法给出加性约化，曲线局部多项式为一。对平凡特征新形式，$U_p$ 的像来自降级的旧子空间，由新旧子空间交为零推出 $a_p=0$。导子级新形式的存在性、好素数的迹与乘法素数的符号匹配仍需证明。TauCeti 的 `IsNewformOf` 只要求几乎处处匹配，其唯一性结论比较两个已给形式。路线图中的全系数公式和存在性声明仍使用占位证明。[新形式依赖及核对](reuse/TAUCETI-LFUNCTION.md#weight-two-newforms-at-the-tate-conductor)
- **扭曲根数。** `TateLevelFrickeForms.coprimeNormalizedFrickeTwist` 从已附着的模形式证明互素二次扭曲的 Fricke 根数公式，并用于所有辅助字符的第一条反射。
- **伴随局部因子、导子与函数方程。** `actualAdjointRight_spec` 给出约定局部因子下的全纯右分支。其好素数逆根由曲线 Satake 参量构造。被剔除素数处的因子仍需指定；需给出计算椭圆导子指数的局部作用及其对称平方指数整性，并核对 `AdjointFiniteMultiplierIdentity`。取 $M_E(u)$ 为三个实际有限反射矩阵在留数向量上的主分量，$\delta_E(u)$ 为有限 Euler 删因子（含不完全 zeta 留数常数），$m_\Gamma(u)$ 为标准导子与 Gamma 乘子。要求在 $0<\Re u<1/2$ 有 $M_E(u)\delta_E(1-u)=m_\Gamma(u)\delta_E(u)$。`adjointOverlapReflection_of_finiteMultiplier` 据此推出 $0<\Re u<1$ 上的真实右分支反射。`CurveArtinConductors` 给出 $Q\mid N^2$，`AdjointReflectionExtension` 给出整延拓，`ActualAdjointGrowth` 与 `AdjointReflectedGrowth` 给出条带增长。
- **四次对称幂。** `CurveFourthPowerInput` 用于 $Q\ge142$ 且 $j$ 非整的 Frey 曲线。其解析部分 `WatkinsFourthPowerEulerInputs` 要求四次对称幂的 Euler 乘积、局部逆根及迹关系、整延拓，以及辅助完成函数的整性、反射和圆盘增长界 $\exp(A r\log(r+2))$。其算术部分把完成因子里的导子识别为自然数 $Q_4$，并识别同一分歧作用的四次幂 Artin 指数。系数域中特征异于 2 时，`squareExponent_eq_adjointExponent` 从坐标等价给出二次幂指数识别。`symmetricFourthConductor_dvd_square` 逐素证明 $Q_4\mid Q^2$，从而得到 Watkins 估计使用的 $Q_4\le Q^2$。由 Euler 迹的对数导数符号和三重零点的圆盘估计，Lean 得到 $[1-1/(25\log Q),1)$ 中的非零性。Martin–Watkins §3 的表 1–3 给出局部惯性类型和 $p=2,3$ 的野分歧计算，可用于核对待构造的局部作用。[Watkins 引理 3.1](https://arxiv.org/pdf/math/0408126#page=4) · [Martin–Watkins 对称幂导子](https://arxiv.org/pdf/math/0604095#page=4)

`ActualAdjointAssembly.lean` 将二次幂输入逐曲线写成 `CurveSymmetricSquareInput`。`ramified.local_cases` 约束被剔除素数处逆根的形状。`artin.elliptic_eq` 要求所给作用的椭圆 Artin 指数等于 Tate 导子的指数，`artin.adjoint_integral` 要求伴随指数为自然数。要将这些字段实例化为曲线本身的局部表示，还需实际构造相应的作用和局部因子。`reflection` 将这些因子确定的右分支同相应的导子、单位模常数及 Gamma 比值联系起来。

## 两个具体对象的约定

`TateLevelFrickeForms.Hypothesis11` 的分母直接使用 `Nat.card` 定义的有理挠群阶，分子使用同样定义的 Sha 阶和几何 Tamagawa 乘积。已有的 `CurveInvariants` 接口在所有模型都要求挠群阶为正，因此内部适配取 $\max(1,|E(\mathbf Q)_{\rm tor}|)$。Lean 用 BSD 等式和 $L(E,1)\ne0$ 推出该处原分母非零，证明适配后的值就是实际阶；用户无需传入一个新的有限性前提。`minimalDifferentialPeriod` 使用全局最小方程上的实微分积分。此处的审计未另行以复均匀化重建周期格。

新入口固定导子、Sha、Tamagawa、挠群和从模形式得到的 L 函数。由 `ActualSectorContinuations.doubleDirichlet` 对实际各类延拓取和除以二，得到 (1.2) 和中心有限阶。`LocalTwistClassData.sectorContinuations` 已从实际特征族和两条反射构造各类延拓。中心留数、其真实轴值和两条导子区间的下界也均有相应的构造。

## 已核对的公开 Lean 项目

- `bjbraams/lean-SCV` 的 Bochner 管域定理及其 31 个模块的依赖闭包已用 Lean 4.36.0 编译。其声明 `SeveralComplexVariables.exists_extension_tubeDomain_convexHull_fin` 和适配定理只依赖 Lean 的三个基础公理。提交 `8e67c93` 的源码闭包、许可证和检查入口已随工程放入 `reuse/`。[源码](https://github.com/bjbraams/lean-SCV/blob/8e67c93adb9342d922c06bf1fbe5301a98847c0e/SeveralComplexVariables/TubeDomain/Bochner.lean)
- TauCeti 的尖点形式、Tate 算法及权二 newform 理论都已按提交固定源码。为新形式的 Fricke 本征关系和 Hecke 递推增加 225 个模块。可用 `lake build +AbcLFunctions.ModularNewformAttachment +AbcLFunctions.ModularAttachmentUnique` 编译两个适配定理。[固定提交](https://github.com/TauCetiProject/TauCeti/tree/5cdecf40e99d5a5ad0833afff31f5b007d68a149) · [依赖与版本适配](reuse/TAUCETI-LFUNCTION.md)
- Murphy 的 Dirichlet 项目提供实原始特征的 Gauss 和符号证明。TauCeti 的导子引理给出互素模数下的导子乘法。`lake env python reuse/check_dirichlet_arithmetic.py` 复核两组闭包及适配。[归档版本](https://zenodo.org/records/23840082)
- `anthropics/fermats-last-theorem` 的 `modularity_of_semistableModel` 以半稳定整数模型为前提。`IsModularModelOfLevel` 在曲线好约化且 $p\nmid N$ 处匹配 Frobenius 迹。本工程的 `freyTwist_hasAdditiveReduction_at_ramified` 证明当奇素数整除无平方因子扭曲参数时，Frey 扭曲在该处有加性约化。因此半稳定定理的范围也未覆盖证明所需的所有扭曲。[FLT 证明](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_WeierstrassCurve_modularity_of_semistableModel.lean#L131) · [模性谓词](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_Modularity.lean#L85-L102)
- `MichaelStollBayreuth/EllipticCurves` 提供 Mordell–Weil、二下降和局部形式群理论，可用于更具体的椭圆曲线基础设施。本工程的伴随函数解析输入需要另外构造。[项目](https://github.com/MichaelStollBayreuth/EllipticCurves)
- `lana-agents/iut` 提供奇残数特征下把分裂乘法约化模型变换为 Tate 曲线的定理。`lana-agents/tate-curves-theta` 提供 Tate 参数及点群一致化。这些公开源码仍需适配本工程的固定依赖版本，并接到 Frey 曲线 Tate 模的惯性作用。[分裂模型定理](https://github.com/lana-agents/iut/blob/main/Iut/Cor312/ThetaData/TateIsomorphism.lean) · [Tate 曲线库](https://github.com/lana-agents/tate-curves-theta)
- TauCeti 的 `WeierstrassCurve.hasse_bound` 及其 392 个模块的源码闭包已通过固定 Mathlib 版本上的 Lake 构建。`HasseSatake.lean` 将其接到 Mathlib 有理曲线的素数系数和 Satake 数据，坏约化时用实际的一次或常数 Euler 因子。[TauCeti Hasse 界](https://github.com/TauCetiProject/TauCeti/blob/5cdecf40e99d5a5ad0833afff31f5b007d68a149/TauCeti/AlgebraicGeometry/EllipticCurve/HasseBound.lean)

## 新增适配的固定版本

对 TauCeti 提交 `fd6b18ab4dabd8983d8c8e1adfd7fe974cef65e1` 的模性模块又逐项核对了声明。`IsNewformOf` 以几乎处处的素数系数匹配定义附着，`level_eq_and_coe_eq` 和 `eq` 的参数均为已有附着，结论是唯一性。同目录的 `SwitchParameter` 证明辅助参数集合的补集有限。此处需要的定理须为每条有理曲线给出导子级上的新形式，并匹配好约化与乘法约化处的素数系数。加性约化处的匹配已在本工程由新形式坏素数消失和 Tate 算法得到。[上游模性声明](https://github.com/TauCetiProject/TauCeti/blob/fd6b18ab4dabd8983d8c8e1adfd7fe974cef65e1/TauCeti/AlgebraicGeometry/EllipticCurve/Modularity/Newform.lean) · [本地素数系数匹配](AbcLFunctions/ModularAdditivePrimes.lean)

Tamagawa 点群指标的传递依赖取自 `dffea2d170346455954ed73ebbc11f4c6bc51ba6`，与早期 Hasse 和 Tate 源码合并。两条等价估值比较引理移植自 `03c4c8828bb4e0589439c3e06b32e9cb9893cc30`。本地增量与 SHA 记录在 `reuse/TAUCETI.md`。[局部 Tamagawa 定理](https://github.com/TauCetiProject/TauCeti/blob/dffea2d170346455954ed73ebbc11f4c6bc51ba6/TauCeti/AlgebraicGeometry/EllipticCurve/Tamagawa/Local.lean)

对称平方正性另有可比对的上游结果。TauCeti 在 `03c4c88` 证明加权条带积分的留数给出 Petersson 内积，内部也有 Parseval 展开。该版本使用 Lean 4.37.0-rc1 与不同的 Mathlib 提交。此处仅核查源码，未将该结果编译为本工程的伴随延拓或 Watkins 零点自由区。本工程采用非负系数和 $\zeta(-2)=0$ 证明给定整延拓的伴随函数在 $1$ 的值为正。相同提交的 `Modularity/Newform.lean` 定义几乎处处匹配的新形式并证明唯一性，本工程所需的全系数存在性仍缺。[Rankin–Selberg 源码](https://github.com/TauCetiProject/TauCeti/blob/03c4c8828bb4e0589439c3e06b32e9cb9893cc30/TauCeti/NumberTheory/ModularForms/Petersson/RankinSelberg.lean) · [模性源码](https://github.com/TauCetiProject/TauCeti/blob/03c4c8828bb4e0589439c3e06b32e9cb9893cc30/TauCeti/AlgebraicGeometry/EllipticCurve/Modularity/Newform.lean)
