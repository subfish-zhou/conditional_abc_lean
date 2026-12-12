# 论文形式化核验

## 2026-12-12 引理 3.3 与定理 1.3

**引理 3.3 对全部有理椭圆曲线的任意小幂估计仍未完成。** 给定精确导子级模形式附着，现已在所有可二次扭到平方自由导子的曲线上证明原文要求的一致下界。对一般曲线，已证 κ ≥ c/[N^(36/5)(1+ω(2N))]，并给出从完整对称平方值到 κ 的显式损失 (1+ω(2N))⁴。Watkins 的引理 3.4 覆盖一般曲线，其一般级解析估计仍缺可直接调用的 Lean 证明。[留数与剩余缺口](reuse/symmetric-power/README.md) · [显式删因子](AbcLFunctions/ResidueEulerLoss.lean)

写 $T=4+\log N$、$D=1+\omega(2N)$。存在对所有曲线共同的 $K\ge1,c>0$。若 $\kappa_E<c/(DT^5)$，则 $L^S(s,\mathrm{Sym}^2E)$ 在 $[1-1/(KT^5),1)$ 有实单零点 $\beta$，它是同半径复闭圆盘里的唯一零点，且 $(1-\beta)/(8D)\le\kappa_E\le KT^4(1-\beta)$。一般级曲线上仍须排除过于接近 $1$ 的这个例外零点。[定理与证明](AbcLFunctions/AdjointExceptionalZero.lean)

**定理 1.3 的新证明已从空环境通过 Lean 内核重放。** `TateLevelFrickeForms.theorem1_3_via_squarefree_twists` 从给定的模形式附着和原文假设 1.1、1.2 推出一般 abc。证明把三元组换为 (a⁴,c⁴−a⁴,c⁴)，其三项之积被 16 整除，故其 Frey 曲线总有平方自由导子的符号扭转。独立核验入口使用 PaperLib 声明的对称幂自守性、强 Hilbert 模性两条外部公理。旧入口对一般 Watkins 下界的要求仍适用于原文逐步推导及定理 3.1。[算术归约](AbcLFunctions/FreyFourthPowerReduction.lean) · [证明及其核验](reuse/symmetric-power/SquarefreeResidue.lean) · [公理清单与重放结果](reuse/symmetric-power/verification.out)

另一项模性工作可直接使用 `theorem1_3_of_exact_modularity M`。它接受工程现有类型 `ConductorLevelModularity` 的证明 M，且留数一侧的传递依赖只额外使用对称幂自守性。`paper_theorem1_3_from_hypotheses` 通过上游现有定理取 M，其签名仅保留该具体族的论文假设 1.1、1.2。两者及所用的留数接口均位于同一个独立核验模块。[交接与核验入口](reuse/symmetric-power/README.md)

论文为 Li、Liu、Zhai 的 *L-functions and the abc conjecture*，PDF 标注日期为 2026-12-08。原件的 SHA-256 为 `5682034440a45ecbed9cb381e6ae877bc5edf448dd9321093bdd61ee36f4c492`。本次从指定目录的工程及 12 月 10 日同工程的续作出发，修复了此前未通过构建的 Frey 主入口，并把新增证明纳入默认构建。

## 引理 3.3 的留数下界（2026-12-12）

记 $N=N_E$，$S=\{p:p\mid 2N\}$，$L_2=L^S(\cdot,\mathrm{Sym}^2E)$。以下结论均使用实际精确级模形式附着 `F : TateLevelFrickeForms`。引理要求对所有 $\delta>0$ 和所有有理椭圆曲线同时证明 $\kappa_E\ge c_\delta N^{-\delta}$，其中 $c_\delta>0$ 与曲线无关。

- **任意曲线，含 CM。** 已证明 $L_2(1)\ge c/N^{36/5}$ 和 $\kappa_E\ge c/[N^{36/5}(1+\omega(2N))]$。在 $\Re s=-3/4$，平滑和的误差为 $O(N^{18}X^{-3/4})$。奇平方贡献 $\gg\sqrt X$，取 $X\asymp N^{72/5}$ 得到上述结果。[幂次估计](AbcLFunctions/IncompleteResiduePower.lean) · [实际留数](AbcLFunctions/ResidueEulerLoss.lean)

写 $T=4+\log N$、$D=1+\omega(2N)$。存在对所有曲线共同的 $K\ge1,c>0$。若 $\kappa_E<c/(DT^5)$，则 $L^S(s,\mathrm{Sym}^2E)$ 在 $[1-1/(KT^5),1)$ 有实单零点 $\beta$，它是同半径复闭圆盘里的唯一零点，且 $(1-\beta)/(8D)\le\kappa_E\le KT^4(1-\beta)$。一般级曲线上仍须排除过于接近 $1$ 的这个例外零点。[定理与证明](AbcLFunctions/AdjointExceptionalZero.lean)
- **固定 $j$ 的族。** 对任意预先指定的有限集 $J\subset\mathbb Q\setminus\{0,1728\}$ 和所有 $\delta>0$，已证明对 $j(E)\in J$ 的全部曲线存在共同的 $c(J,\delta)>0$。平方自由二次扭曲在共同的好素数处保持迹的平方。这个族允许导子无界。[固定 $j$ 证明](AbcLFunctions/FixedJResidue.lean)
- **小指数的一条解析归约。** 令 $T=4+\log N$，在 $|s-1|\le 1/(2T)$ 上已证明 $|L_2(s)-L_2(1)|\le CT^4|s-1|$。令 $L_4$ 为实际曲线删去 $S$ 后的四次对称幂欧拉积。在 $x>1$ 有 $1\le |\zeta(x)|^2|L_2(x)|^3|L_4(x)|$。对给定曲线族，若每个 $\eta>0$ 都有一致估计 $|L_4(1+N^{-\eta})|\le D_\eta N^{\eta/2}$，则该族满足引理的全部指数。该四次幂上界仍是定理前提。另一条已验证的归约只需直接对 $L_2$ 证明统一的实零点分离。[邻域估计](AbcLFunctions/IncompleteAdjointAtOne.lean) · [四次对称幂的条件与结论](AbcLFunctions/IncompleteFourthMoment.lean) · [实零点归约](AbcLFunctions/IncompleteAdjointWatkins.lean)

一般曲线的 $0<\delta\le 36/5$ 尚缺证明。Watkins 引理 3.4 给出大对称平方导子时覆盖 CM 的完整 $L$ 值下界，并另行处理 CM 的分解。Tau Ceti 已形式化从对称幂解析性与非零性推出 Sato–Tate 的步骤，该定理显式要求给出这些解析性质。PaperLib 的 Hecke 特征延拓涉及数域上的一维特征，其与这里特殊 $j$ 曲线的实际欧拉因子仍需识别。[Watkins](https://arxiv.org/abs/math/0408126) · [Tau Ceti 源码](https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/NumberTheory/SatoTate/SymPowerLFunction.lean) · [PaperLib 源码](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/ClassFieldHecke/HeckeAnalytic/HeckeCharacterL.lean)

## 以原始 TeX 为准的核验（2026-12-11）

**全文尚未通过。** 定理 1.3 要从论文的假设 1.1、1.2 推出 abc。Lean 可以从它们和下表列明的额外输入推出同一个结论。用户提供的 `LiLiuZhai ABC.tex` 的 SHA-256 为 `4eb8294607dd0a1e2820a1ae3476e0139bbee886b769f186ae3fcee432f9b28b`。

| 原文及范围 | 工程中的结论 | 使用时仍需提供 |
| --- | --- | --- |
| 定理 1.3、引理 3.3 | 按 Martin–Watkins 的 Kodaira 表构造 $Q_{>3}$ 和删去处 $p>3$ 的因子。在所有 $p>3$ 的 $I_0^*$ 素数处同时扭转，所得椭圆导子整除 $2^8 3^5 Q_{>3}$。对任意有界 $Q_{>3}$ 的族，Sturm 方法给出一致留数估计，允许原椭圆导子无界。 | 论文假设 1.1、1.2，精确导子级模性，以及在 $Q_{>3}$ 充分大时对恢复后的值证明 $a/\log(N^2)$ 下界。PaperLib 的独立入口把模性追到一条上游公理。[主定理](AbcLFunctions/MartinWatkinsEuler.lean) · [扭转导子](AbcLFunctions/KodairaTwistRepresentative.lean) · [模性审计](reuse/paperlib/verification.out) |
| 定理 3.1，所有有理椭圆曲线 | 由统一留数下界和假设 1.2 推出全体曲线的一致小扭转。已验证任意固定门槛以下的 $Q_{>3}$ 分支。 | 精确导子级模性、假设 1.2 及覆盖一般有理曲线的大导子估计。Watkins 原文引理 3.4 包括复乘曲线。[定理签名](AbcLFunctions/MartinWatkinsEuler.lean) · [完整欧拉积与删因子比较](AbcLFunctions/WatkinsSmallEulerFactors.lean) |
| 引理 2.1、命题 3.5 | 对所有有理椭圆曲线，Tate 算法给出局部椭圆导子指数上界 8、5、2，分别对应 2、3、较大素数。在精确级模形式附着下，双 Dirichlet 级数与实际 Rankin 延拓的临界线小幂界，在任意曲线族上双向等价。[导子上界](AbcLFunctions/SmallAdjointTwistSupport.lean) · [命题 3.5](AbcLFunctions/RankinWideEquivalence.lean) | 精确级模形式附着。该等价性允许导子无界的族。 |
| §3.4，式 (3.15) 与半整数权比较 | 在 Re w>3/2 有 $Z=\zeta^S(2w)R$，且 $R$ 在全平面亚纯延拓。对给定的权 3/2 尖点形式 $g$，$D_g(w)$ 在 Re w>1 绝对收敛。两种符号的平方类系数恒等式都已在实际 Fourier 系数上验证。 | 式 (3.15) 使用椭圆曲线的模形式附着。系数比较使用原文对 $g$ 及所选平方类给定的 Hecke 和 Waldspurger 关系。固定形式的收敛常数可依赖 $g$。[尖点形式](AbcLFunctions/HalfIntegralCuspRankin.lean) · [亚纯延拓](AbcLFunctions/RankinMeromorphic.lean) |
| §4.2 的 GRH 分支 | 算术归一化的 GRH 给出 Re s>1 无零点。以 s=10 为中心，在内盘控制 L−1，在外盘由模形式控制增长，取全纯对数并用三圆插值。由此得到对整个曲线族一致的中心值界 ∣L(E,1)∣≤Cε N^ε。对实际 Frey 平方自由扭转可取 θ=1/2，进而得到指数 2+ε。 | 临界线界使用模形式附着及这些扭转的 GRH。高度结论另用假设 1.1 和最终留数下界。此处独立证明了论文所需的 GRH 后果；Chandee 的显式常数未在这个入口中使用。[GRH 入口](AbcLFunctions/FreyGRH.lean) |
| §4.2 的二次大筛分支 | Heath–Brown 二次大筛覆盖全部行列尺度。`paper_frey_seven_eighths` 从附着的模形式推出 $\theta=7/8$。`paper_eleven_fourths_of_watkins` 给出 $c\ll_\varepsilon R^{11/4+\varepsilon}$。 | $7/8$ 的解析界使用模形式附着。高度结论另用假设 1.1 与大导子留数估计。[§4.2 入口](AbcLFunctions/FreyHeathBrownVerified.lean) · [大筛原证明](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/Ostmann/QuadraticSieveHeathBrown.lean) |
| 备注 4.2 | 对任何 B，Tate 导子小于 B 的 Frey 本原正整数三元组构成有限集。已把多处 Roth 定理、有理数高度和本工程的实际导子接到 `remark42_abc_of_average_sha_algorithmicConductor`。 | 此结论在单独的 Lean 4.37.0-rc1 工程中验证。平均 Sha 等备注自身的解析和算术输入见定理签名。[入口](Roth437/IntegratedRemark.lean) · [构建记录](Roth437/integrated-audit.txt) |

### 精确导子级的模性（2026-12-12）

一般有理椭圆曲线的无额外公理证明仍缺。Lean 已验证任意有理变量变换保持完整椭圆 $L$ 级数，故只须在全局极小整数方程上构造附着。给定固定环境级 $N$ 上无界多个剩余特征的归一化本征形式，能抽取一个平凡特征的特征零新形式，级 $M$ 整除 $N$，并保留指定的级外素数系数。在 $p\parallel M$ 且 $p\parallel N_E$ 处，若实际椭圆符号是模形式 Frobenius 多项式的一个根，则在 $2(p+1)$ 非零的剩余特征中一次比较即可确定特征零符号。一般曲线的剩余形式存在性、精确级和这个局部 Frobenius 条件仍须证明。[极小模型](AbcLFunctions/ModularMinimalModel.lean) · [模型点数](AbcLFunctions/ModularModelTrace.lean) · [除数级新形式](AbcLFunctions/ModularResidualDescent.lean) · [局部符号](AbcLFunctions/ModularSteinbergSign.lean)

设 $f$ 是某个正级 $M$ 的平凡特征权二正规化新形式，$N_E$ 为 Tate 算法导子的范数。在素数 $p$ 处，若 $a_p(f),a_{p^2}(f)$ 分别等于曲线的相应系数，则 Lean 已证明

$$
\min(v_p(M),2)=\min(v_p(N_E),2).
$$

曲线侧从局部 Euler 多项式得到 $a_p^2-a_{p^2}=p\,\mathbf 1_{p\nmid N_E}$。新形式侧的 Hecke 递推识别 $p\mid M$，Atkin–Lehner 的非消失与消失定理进一步识别 $p^2\mid M$。所有素数的上述两项匹配还能推出全部 Fourier 系数匹配。当 $N_E$ 平方自由时，这给出 $M=N_E$。对未扭转的 Frey 曲线，每个奇素数处的指数已确定。[局部比较和平方自由情形](AbcLFunctions/ModularLevelRecovery.lean)

如果另有 $M\mid N_E$，则每个 $p>3$ 的指数都已确定，包括加性素数。一般情形只需在 $p\in\{2,3\}$ 且 $p^3\mid N_E$ 时补上 $v_p(N_E)\le v_p(M)$，即可构造工程要求的 `ConductorLevelModularity`。对于满足 $p\mid\Delta\Rightarrow p\nmid c_4$ 的半稳定整数模型，FLT 工程使用的、与判别式有相同素支集的平方自由级也已证明等于 Tate 导子的范数。[一般入口及半稳定模型](AbcLFunctions/ModularLevelRecovery.lean)

对每条有理椭圆曲线构造上述候选新形式、证明级的整除和剩余野指数下界，仍需要一般模性及局部相容性。PaperLib 的完整精确级推论依赖其声明的强 Hilbert 模性公理。经典数学中的模性定理覆盖一般有理椭圆曲线。[PaperLib 审计](reuse/paperlib/verification.out) · [Breuil–Conrad–Diamond–Taylor](https://doi.org/10.1090/S0894-0347-01-00370-8)

17 项模性比较声明的传递依赖已由官方 `leanchecker --from-export` 从空环境重放，`#print axioms` 只列出 `propext`、`Classical.choice` 和 `Quot.sound`。[内核重放](kernel-replay.out) · [公理清单](audit.out)

### 原文公式的逐项核验

**引理 3.3 的系数平方均值。** 记 $a_E(n)$ 为曲线的算术归一化系数，$S$ 为整除 $2N$ 的素数集。给定精确导子级模形式附着，Mathlib 的 Wiener–Ikehara 定理在此给出

$$
\lim_{X\to\infty}\frac1X\sum_{\substack{1\le n<X\\(n,2N)=1}}
\frac{|a_E(n)|^2}{n}=\frac{\kappa_E}{\zeta^S(2)},\qquad
1\le\zeta^S(2)\le\pi^2/6.
$$

在任意曲线族上，$\kappa_E\gg_\delta N_E^{-\delta}$ 等价于存在对全族共同的 $c_\delta>0$，使每条曲线有任意大的整数 $X$ 满足上述有限平均至少为 $c_\delta N_E^{-\delta}$。各曲线的 $X$ 可不同。新入口 `theorem1_3_of_frey_rankinSquareMean` 在非整 $j$ 的 Frey 族上使用这个算术条件。极限等式已证，族的一致下界仍待证明。[系数均值及主入口](AbcLFunctions/RankinSquareMean.lean) · [Mathlib 的 Wiener–Ikehara 定理](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/WienerIkehara.lean#L693)

**引理 3.3 同时扭转后的精确留数。** 令 $d$ 为所有 $p>3$ 的 $I_0^*$ 坏素数的乘积，$G=E^{(d)}$。在 $\Re s>0$ 上，将 $E$ 的不完全伴随函数乘上这些素数处的表列因子，恰得 $G$ 的不完全伴随函数。在 $s=1$ 处有

$$
\kappa_E=\kappa_G\prod_{p\mid d}(1-p^{-1})L_p(1,\mathrm{Sym}^2G)^{-1}.
$$

乘积一致地至少为 $c_\delta d^{-\delta}$。扭转后的曲线在 $p>3$ 的坏素数中已无 $I_0^*$ 型，所以整个族的次幂下界与在 $d=1$ 子族上的下界等价。这一归约涵盖无界导子，$d=1$ 子族仍需单独的一致估计。[扭转与留数证明](AbcLFunctions/KodairaTwistResidue.lean)

主工程移植了 OpenAI Ostmann 项目的 255 个 Lean 源文件，把完整的有理二次大筛接到本文实数端点、任意复系数与受限行列集上。下文关于自行重证 Heath–Brown 引理 3、6、7 的记录属于另一条推导。[上游与移植说明](reuse/ostmann/README.md) · [定理签名与公理](audit.out)

在 Frey 族上，$Q_{>3}$ 等于整除 $abc$ 的素数 $p>3$ 之积的平方。$Q_{>3}<142$ 时原椭圆导子至多为 8448。恢复 $p>3$ 处的乘法约化因子使 $s=1$ 处的范数至多增加到原来的 $5/4$。对一般曲线，在 2、3 两处恢复各自至多三个模长不超过 1 的逆根，总范数损失至多为 64。[Frey 曲线局部表](AbcLFunctions/FreyWatkinsTable.lean) · [小素数的比较](AbcLFunctions/WatkinsSmallEulerFactors.lean)

对一般曲线，若 $p>3$ 的坏约化类型为 $I_0^*$，则对每个复参数 $s$，Martin–Watkins 表在 $p$ 处给出的欧拉因子等于上述全局扭转曲线在 $p$ 处的实际好约化对称平方因子。证明比较了按 $p$ 单独扭转和按全部选定素数扭转后的 Frobenius 迹平方。[局部因子等式](AbcLFunctions/KodairaTwistEuler.lean)

引理 3.3 在给定精确级模形式附着之后，对每条曲线验证了四件事：中心切片在正实部半平面除 1 外全纯，在 1 处的亚纯阶数恰为 −1，沿穿孔邻域的留数极限等于不完全对称平方值乘以有限局部密度，以及对每个固定闭竖条带有高度多项式增长界。留数随曲线变化的一致下界另见主入口。[引理 3.3](AbcLFunctions/PaperCentralPole.lean)

命题 3.5 用到的两个 Gamma 因子比，在左边界的高度幂分别为 5/4 和 5/2。第 4.2 节的两种临界线条件在任意给定曲线族和任意固定 θ≥0 下等价，允许两侧的高度指数不同。[Gamma 因子](AbcLFunctions/RankinGammaExponents.lean) · [带导子指数的等价性](AbcLFunctions/RankinWideEquivalence.lean)

两种符号的半整数权系数比较均已核验。正 d 的版本在负一扭转曲线上应用给定的 Hecke 关系和 Waldspurger 公式，得到原曲线的中心值与 Q 权重。对复数 w，还证明把分母从 |d|m² 换成 |D|m² 时因子恰为 (|D|/|d|)^w，并保留全部删去的局部 Euler 因子。[正扭转及判别式换算](AbcLFunctions/HalfIntegralComparison.lean)

§2.2 的例子中，正交公式在限制到奇 Dirichlet 特征后给出同余于 m 和 −m 两个指标之差；当 n、m 位于 [N/3,2N/3] 时，这正好是 n=m 与 n+m=N 的指标之差。[奇特征投影](AbcLFunctions/OddCharacterProjection.lean)

命题 2.3 已在实际构造的投影级数上验证。猜想 2.2 的导子界允许两种符号及任意平方类特征；取平凡特征并平均两种符号，就得到假设 1.2 的导子界，同时保留原来的常数及高度指数。[投影猜想与标量级数](AbcLFunctions/FreySectorScalarRows.lean)

§3.4 第 866–875 行另给出一个无权第一矩条件。对所有满足 0<|d|≤X 的有符号平方自由整数，若完整中心值之和至少为 mXN^(−η)，则有一项至少为 (m/2)N^(−η)。这里允许 d 与 2N 有公因子。取 X=AN^η，配合假设 1.1 及精确级模形式附着，得到该段陈述的 abc 推论。无权第一矩界在此处是原文另设的前提。[无权第一矩与定理 4.1](AbcLFunctions/FreyUnweightedMoment.lean)

在二次大筛的引用证明中，Heath–Brown 引理 2 的大公因子约化、引理 11 的 Jacobi–Poisson 求和，以及引理 13 式 (15) 的主项、有限频率截断和对任意实数 A>0 的一致余项 O(X/J^A)，已分别建立。引理 2 中缩小的尺度对系数向量一致。余下中间区域的大筛证明需要引理 7 的矩形估计。[引理 2](AbcLFunctions/JacobiGcdReduction.lean) · [引理 11](AbcLFunctions/JacobiPoisson.lean) · [引理 13](AbcLFunctions/JacobiPoissonTail.lean)

在每个整除 abc 的奇素数处，实际 Frey 曲线的二进 Tate 模上都存在惯性元素，把一个向量送到与它及其相反数均不同的向量。证明在代数闭包中逐级构造挠点，并通过素于 p 的单位根生成域的赋值和剩余类识别惯性群。将标量从 ℤ₂ 扩张到 ℚ₂ 后，同一元素移动对称代数的一项二次齐次元。这证明几何对称平方在每个奇坏素数处分歧。独立 4.37 工程在一般奇剩余特征局部域上证明，对坏约化的曲线，若实际 Tate 模的对称平方在惯性上平凡，则用任一素元二次扭转后有好约化。[实际对称平方](AbcLFunctions/FreySymmetricSquareRamification.lean) · [局部扭转](Roth437/TateInertia.lean)

在主工程内，奇素数 p 的驯 Artin 指数直接定义为实际对称平方模对惯性不变空间的商的 ℚ₂ 维数。该指数为正当且仅当 p 整除 abc。在好约化处，惯性在每个二幂阶几何挠点上的作用都平凡。若 Qₜ 是全部奇驯因子的乘积，则有无附加算术前提的整除 N | 256Qₜ。在主入口 `theorem1_3_of_watkins_artin_factors` 中，将 Qₜ 乘以 2 处的因子和奇坏处的 Swan 因子，得到 Q。该 Q 外的奇素数处几何对称平方不分歧已在工程内证明。仍须给出这些剩余指数及完整局部 Euler 因子并验证 Q≤N²、逆根的度数和模长界以及 Q≥142 时完整值的 Watkins 估计。[驯指数](AbcLFunctions/FreyTameConductor.lean) · [惯性在好约化处的作用](AbcLFunctions/FreyGoodTateInertia.lean) · [局部因子版本的主入口](AbcLFunctions/FreyArtinWatkins.lean)

### 对疑似原文缺口的判定

主工程用实际 Frey 曲线的全部二幂挠点处理奇处野惯性。每个二幂除点域的扩张次数是 2 的幂，对奇 p 是驯扩张。于是绝对野惯性逐点固定 Tate 模及其对称平方。由对称平方的三个生成元得到 Qₜ | N³。主入口把 Q 写成 2ᵉQₜ。若 e 等于下文的几何和，Lean 从完整野部至多 858 和实际惯性不变空间余维至多 3 得到 e≤861。主入口中还需实例化该比较等式、完整值的 Watkins 下界和坏处 Euler 因子。[奇处野惯性](AbcLFunctions/FreyWildInertia.lean) · [奇驯导子](AbcLFunctions/FreyTameBound.lean) · [主定理与二处比较](AbcLFunctions/FreyDyadicWatkinsComparison.lean)

在 2 处，令 L=ℚ₂(E[3])。已证 [L:ℚ₂] 整除 48，高阶三幂分点域相对于 L 的次数为三次幂。主工程证明了在任一有限 Galois 子扩张上绝对野惯性的像恰为 G₁。证明先在奇次单位根域和有限层的交上控制惯性位移，再用中国剩余定理及 Krull 紧致性得到固定所有奇次根的提升。固定 L 的野惯性逐点固定每一层 E[3ⁿ]，因此真实 Sym² V₃(E) 的野惯性作用经整个 G₁ 分解。对每个 Gⱼ 的不变空间取余维，以 |Gⱼ|/|G₀| 加权，从 j=1 起求和，结果至多 858。这里 Gⱼ 在 j≥287 时平凡，对称平方维数至多 3。[绝对野惯性](AbcLFunctions/FreyDyadicWildAction.lean) · [圆分交域](AbcLFunctions/DyadicUnramifiedIntersection.lean) · [有限层满射](AbcLFunctions/DyadicRadicalLift.lean) · [完整有限分歧层上的上界](AbcLFunctions/FreyDyadicLowerSwan.lean)

独立的 Lean 4.37.0-rc1 工程在实际三分点域上也验证了标准绝对野惯性满射到 G₁、绝对上编号群在 φ(j) 处的像等于 Gⱼ，以及 φ(j+1)−φ(j)=|Gⱼ₊₁|/|G₀|。要在定理 1.3 中使用 858，还需在同一工具链内把该表示上的有限和与塔无关的标准 Swan 导子比较，并对接 Watkins 采用的导子及坏 Euler 因子。[标准上编号](Roth437/DyadicDivisionInertia.lean) · [独立构建记录](Roth437/dyadic-division-audit.txt)

Heath–Brown 引理 14 的二次相位 Fourier 积分适用于两种符号。与引理 13 合并后，两组零频项化为同一半轴积分。对平方自由的 Δ，两个截断 Möbius 系数只可能在 K<w≤KΔ² 上不同，且其差 γ 满足 |γ(w)|≤2τ(w)。每个非零项都可写为 w=rs²，其中 r 平方自由，s 整除 Δ。实际两主项之差等于这个区间上的双线性和。保留 K^(−1/2) 的估计已把它控制在相应矩形上的 Jacobi 大筛范数内。在 Heath–Brown 的递推假设 (14) 下，这个范数已由容许指数 ξ 控制，并已得到两项主项之差的界。乘上原文的公共积分因子后，这两项对引理 6 的贡献已有正确的两项误差界。对给定长度的矩形上界，原文式 (19)–(21) 所用的实数不等式已证。对第 6 节的实际 Σ₅，在整块 B≤v≤2B 上共用的除子与频率截断、零频主项及截断余项也已验证。引理 3 的非零频率估计及其与引理 4 的结果在引理 6、7 中的合并仍待证明。由引理 7 到完整大筛的迭代已经证明。[零频计算](AbcLFunctions/JacobiParabolicPoisson.lean) · [系数支撑](AbcLFunctions/JacobiMainCancellation.lean) · [双线性余项](AbcLFunctions/JacobiMainBilinear.lean) · [主项之差](AbcLFunctions/JacobiMainRectangle.lean) · [引理 6 的主项](AbcLFunctions/JacobiLeadingRecursion.lean) · [误差中的数值不等式](AbcLFunctions/JacobiRecursiveErrors.lean) · [Σ₅ 的截断](AbcLFunctions/JacobiSigmaFive.lean) · [大筛迭代](AbcLFunctions/JacobiSieveIteration.lean)

在递推假设 (14) 下，引理 4 的原始 Σ₄ 与 M₄ 之差已有统一误差估计，对数和除数权重均已吸收。引理 3 的 Σ₃ 已完成 Möbius–Poisson 展开、非零频率的唯一分解，在原刊截断条件下对任意复系数验证了 b>K 部分的任意幂衰减。对 b≤K 的四个分支，已作第二次 Poisson 变换，并在整个二进区间使用同一组截断参数。余下各区间与除数的整体求和、零频合并、两个除数修正项的双线性估计，以及引理 6、7 的合并和参数选择。[Σ₄ 统一误差](AbcLFunctions/JacobiSigmaFourEpsilon.lean) · [Σ₃ 的完整截断](AbcLFunctions/JacobiSigmaThreeTruncation.lean) · [低频分解](AbcLFunctions/JacobiSigmaThreeLow.lean) · [逐区间误差](AbcLFunctions/JacobiSigmaThreeDyadic.lean)

命题 3.5 中引用的 ζ 估计也按原文的高度依赖形式接入。对 t≠0，删因子的 ζ 在 1+2it 处有上界 Cε N^ε (∣t∣⁻¹+log(3+∣t∣))，其倒数有上界 Cε N^ε log⁷(3+∣t∣)。其中大高度来自与本工程使用同一 Mathlib 版本的 PrimeNumberTheoremAnd，小高度和导子因子在本工程证明。[精确估计](AbcLFunctions/RankinZetaLog.lean)

对二次大筛的均衡区间，平方放大法将 q,n≤X 的算子范数平方控制在 Cε X^(3/2+ε)。Heath–Brown 的目标指数为 1+ε。对局部曲线，已在有理曲线的奇素数处验证“经 p 扭转后好约化”等价于原曲线的 Kodaira 类型为 I₀*。从真实对称平方不分歧推出该类型的环节，还涉及曲线的惯性表示。[平方放大](AbcLFunctions/JacobiAmplification.lean) · [Kodaira 判别](AbcLFunctions/IStarZeroUntwist.lean)

1. 式 (3.6) 的“对 X>0”需要补充条件。对 0<X≤1/2，正整数 ∣d∣m² 必须严格小于 2X，故没有任何正权重项。原文第 835–845 行选取的 X 满足 M(X)≥κX/2>0，能保证非空并合法作平均比较。这一处可在原证明中局部修正。[空支撑与正矩](AbcLFunctions/MomentMaximumScope.lean)
2. 仅匹配椭圆导子指数的抽象表示不能替代实际 Tate 模。对 Frey 三元组 (1,148,149)，已证明存在一组合法的抽象 `CurveArtinConductors` 数据，使其伴随导子为 1，曲线在 149 处坏，且经 149 扭转后仍坏。文中实际使用真实惯性作用。这个反例定位的是现有 Lean 接口不足；它没有给出引理 3.3 或定理 1.3 的反例。[机器证明](AbcLFunctions/ArtinRealizationCounterexample.lean)
3. Watkins 的文献下界是对完整对称平方 L 函数，门槛是 N′≥142，而目标是删去 2N 处 Euler 因子后的实际留数。Watkins 引理 3.4 与 §3.1 分别给出下界和 N′≤N²。工程已证明恢复有限局部因子时的极限等式以及用下界控制删因子后的值。要消去额外输入，须将这个具体欧拉积与文献对象识别，并实例化文献下界或给出等价强度的直接证明。[Watkins 原文](https://arxiv.org/abs/math/0408126) · [完整值的极限](AbcLFunctions/WatkinsEulerTransfer.lean)

### 验证方式

主工程默认构建通过，Lake 报告 21,120 个作业，含缓存依赖。严格审计检查了 574 项不同声明，传递公理只有 `propext`、`Classical.choice`、`Quot.sound`。数学前提可从定理签名读取。模块级内核重放使用已构建的依赖。单独导出的 PaperLib 模性入口及两个主推论的完整依赖已从空环境重放，记录中另有一条明确列出的上游模性公理。[默认构建](lake-build.out) · [主工程签名与公理](audit.out) · [模块级重放](kernel-replay.out) · [PaperLib 审计](reuse/paperlib/verification.out)

主工程使用 Lean 4.36.0。运行 `lake build` 及 `lake env lean -DwarningAsError=true Audit.lean`。核对 [Lake 日志](lake-build.out) 和 [类型与公理审计](audit.out) 中的定理签名。审计输出中的 `propext`、`Classical.choice`、`Quot.sound` 属于 Lean 的基础公理；列在定理左边的显式参数需要另行构造。Lake 任务数包含 Mathlib 与本地缓存。独立的 4.37 目标、复验指令和版本固定方式见 [Roth437](Roth437/README.md)。

## 较早版本的记录

下列旧状态按写作时版本保留。上表更新了其中对命题 3.5、GRH、局部导子、二次大筛和 Roth 的说明。

### 前一版核验

**定理 1.3 尚未只凭论文假设 1.1、1.2 通过 Lean。** 当前主入口是 [SturmResidue.lean](AbcLFunctions/SturmResidue.lean)。除这两个假设外，它需要实际有理椭圆曲线在 Tate 导子级的权二模形式附着，以及对非整 j、导子趋于无穷的 Frey 曲线族的一致不完全伴随留数下界。后一项要求对每个 δ>0，存在同一个 b>0 和阈值 B，使该族中每个 N>B 都有 κ≥bN⁻ᵟ。工程已证明逐曲线正性和每个有界导子区间上的一致正下界。

### 与原始 TeX 对齐的新证明

原稿为 `LiLiuZhai ABC.tex`，SHA-256 为 `4eb8294607dd0a1e2820a1ae3476e0139bbee886b769f186ae3fcee432f9b28b`。

| 原文位置 | 本轮核验到的数学结论 | 显式输入 |
| --- | --- | --- |
| §3.5，命题 3.5 | `frey_proposition3_5` 对任意 Frey 子族（允许导子无界）给出双 Dirichlet 级数与实际 Rankin–Selberg 延拓的临界线小幂界双向等价。宽条带右边界 Re w=7/4 用凸性；左边界 Re w=−3/4 用三个反射矩阵；再以内插和圆盘最大模控制 w=1/2。 | Frey 族只需模形式附着。一般曲线族的版本另取实际辅助扭曲在坏素数 2、3、p≥5 处的导子指数上界 8、5、2。[RankinWideEquivalence.lean](AbcLFunctions/RankinWideEquivalence.lean) |
| §4.2，第 1152–1174 行 | 对每个与 2N 互素的奇基本判别式 D，坏素数处的删因子乘积在整个复平面上相同；推得导子恰为 N·abs(D)²、Fricke 特征值按 χ_D(−N) 扭转，以及无剩余 Euler 商的精确中心值展开。`frey_auxiliary_exact_jacobi_series` 把它写成原文实际的正 Jacobi 分母，涵盖 d 模 4 的两种符号。 | 精确导子级模形式附着 F。证明先用两条函数方程得到有限 Euler 商的反射关系，再用右半平面的双向界和 Liouville 定理识别该商。见 [CoprimeTwistFull.lean](AbcLFunctions/CoprimeTwistFull.lean)。 |
| §4.2，第 1205–1246 行 | 已证明实际正则化特征行的三次反射恒等式和标量的两符号行平均。整个三次矩阵作用将右侧向量的一致上界 U 送到 Bδ(1+abs(t))ᵏ N^(1+4ρ+δ)U，0≤ρ≤1/4，k 对 δ、ρ 一致。在 2 处，椭圆归一化导子指数 ≤8，Dirichlet 导子指数 ≤3；留存项满足 Q·cond(χ) 整除 2¹¹N²。 | 模形式附着用于全局反射。所有平方自由 Frey 扭曲的 Tate 导子指数 ≤8 本身无此外部输入。见 [FreyTateBridge.lean](reuse/FreyTateBridge.lean)、[FreyCentralBAB.lean](AbcLFunctions/FreyCentralBAB.lean) 和 [FreyLeftTripleMatrix.lean](AbcLFunctions/FreyLeftTripleMatrix.lean)。 |
| §4.2，第 1194–1248 行，不采用 GRH 的分支 | 实际标量级数的右界指数为 1/4+ε，左界为 3/2+4ρ+ε 并带高度多项式。插值给出临界线指数 7/8+ε；再加入假设 1.1 和上述留数下界，推得 c≤Cε·rad(abc)^(11/4+ε)。 | 精确导子级模形式附着及 Heath–Brown 二次大筛。大筛本身仍为显式输入。见 [FreyHeathBrownBoundary.lean](AbcLFunctions/FreyHeathBrownBoundary.lean) 和 [FreyEffectiveEndpoints.lean](AbcLFunctions/FreyEffectiveEndpoints.lean)。 |
| §4.2，第 1204、1244–1248 行，Chandee 分支 | 由实际扭曲中心值的导子任意小幂界得到所有特征行的右界 N^ε、标量左界 N^(1+4ρ+ε) 及临界指数 1/2+ε。加入假设 1.1 和同一留数下界，得到算术指数 2+ε。大导子显式式子到一致任意小幂界的推导已完成，小导子部分用统一凸性界。 | 模形式附着及 Chandee 原文的显式中心值估计。GRH 推出该显式不等式的文献证明尚未形式化。推导这一路不使用 Heath–Brown 大筛。见 [FreyChandeeNormalization.lean](AbcLFunctions/FreyChandeeNormalization.lean) 和 [FreyChandeeBoundary.lean](AbcLFunctions/FreyChandeeBoundary.lean)。 |

**§3.5 推出 abc 的入口。** [FreyRankinMain.lean](AbcLFunctions/FreyRankinMain.lean) 的 `abc_of_hypothesis11_and_34` 以 `F : TateLevelFrickeForms`、`F.EventualFreyResidueLower`、假设 1.1 和假设 3.4 为参数，结论是 `AbcConjecture`。将 3.4 限制在 Frey 族上也足够。此处的命题 3.5 已移除 Heath–Brown 大筛输入。仅 §4.2 的 7/8 边界路线在本工程仍用到大筛。

**引理 3.3 的 Frey 小导子部分。** 若正整数 Q 含有所有整除 abc 的奇素因子，那么 `frey_conductor_dvd_of_odd_bad_support` 给出 N∣2⁸Q。取 Q 为实际对称平方导子 N′ 时，只需验证这些奇素数分歧。于是 N>36096 落入 Watkins 的 N′≥142 范围；若再已知 N′ 是平方，N>2816 已足够。Sturm 界处理有界 N。将真实曲线的 Tate 模与这里的 Artin 导子及完整 L 值识别，仍是应用到论文的前提。[FreyWatkinsThreshold.lean](AbcLFunctions/FreyWatkinsThreshold.lean)

### 原文与剩余证明

- **有一处可定位的表述问题。** TeX 第 714–724 行允许任意 X>0。若 X≤1/2，则支撑条件要求正整数 abs(d)m²<2X≤1，式 (3.6) 的最大值取自空集。第 835–845 行的实际应用先得 M(X)≥κX/2>0，这保证正权重项存在，并使平均值比较方向成立。带此前提的版本已验证。[MomentMaximumScope.lean](AbcLFunctions/MomentMaximumScope.lean)
- **主定理的瓶颈是引理 3.3 的族估计。** 第 790–800 行先用 Watkins 在对称平方导子 N′≥142 时的 0.033/log N′ 下界，再处理小 N′ 并删去坏因子。Watkins 的导子比较 N′≤N² 见 §3.1，显式下界见引理 3.4。工程需要把文献的完整对称平方 L 函数、导子和局部因子与当前双 Dirichlet 级数的实际留数识别。逐曲线的正性允许下界依赖于曲线；这一步需要整个无界导子族共享下界。现有分析未给出定理 1.3 的反例。[主定理入口](AbcLFunctions/SturmResidue.lean) · [Watkins 原文](https://arxiv.org/abs/math/0408126)
- **其他全文缺口。** 一般有理椭圆曲线版定理 3.1 需要覆盖一般曲线的一致留数估计。对任意有理椭圆曲线族，命题 3.5 的双向证明已归约到局部导子指数的经典上界。一般曲线上的这些局部上界仍需证明；有限像的族和任意 Frey 子族已有双向证明。备注 4.2 的固定支撑 S-单位有限性，以及大筛和从 GRH 到实际扭曲中心值估计的引用，仍须以与本工程相容的证明接入。[RankinSectorStrip.lean](AbcLFunctions/RankinSectorStrip.lean) · [Remark42SUnits.lean](AbcLFunctions/Remark42SUnits.lean) · [Chandee 原文](https://arxiv.org/abs/0906.4177)

**备注 4.2 的有界导子分支。** `RidoutRationalPlaces.lean` 已把工程的固定支撑条件接到多处 Roth–Ridout 定理的有理数陈述：数域归一化的 p 处绝对值等于具体 p 进范数，单位区间上的乘性高度等于分母，并处理了各处的不同逼近目标及乘积。上游 TauCeti 已有满足数学要求的数域定理 `NumberField.finite_setOf_prod_min_one_le`。其固定提交使用 Lean 4.37.0-rc1；本工程使用 4.36.0，尚未将该定理及其导入闭包移植到当前构建。`remark42_bounded_conductor_of_multiplaceRoth` 的签名保留这一输入。[有理数特化](AbcLFunctions/RidoutRationalPlaces.lean) · [上游数域定理](https://github.com/TauCetiProject/TauCeti/blob/7b3756870dafe2595ad49afcfcfc998c7cd47c2f/TauCeti/NumberTheory/DiophantineApproximation/Roth/NumberField.lean#L290)

**可复用的文献定理与 Lean 接口。** `theorem1_3_of_frey_symmetric_powers` 把模性存在性的具体要求降到精确导子级的新形式、平凡中心特征和所有 p²∤N 处的系数匹配。现有仅针对半稳定模型且只给好素数处匹配的结果无法覆盖本文所有辅助扭曲。上游已有局部 Néron–Ogg–Shafarevich 判据；将扭曲的惯性表示与工程中的 Artin 导子对象识别，以及一般曲线的全局有限性，仍需独立工作。对大筛，Jacobi 矩阵的对偶和互反只完成 Heath–Brown 估计的一部分。[本工程模性接口](AbcLFunctions/FreyPaperMain.lean) · [局部 Néron–Ogg–Shafarevich 判据](https://github.com/TauCetiProject/TauCeti/blob/5c2bf7589c6121322ff661208f7b49e89ac24a01/TauCeti/AlgebraicGeometry/EllipticCurve/TateModule/GoodReduction.lean#L196) · [上游大筛进度](https://github.com/TauCetiProject/TauCetiRoadmap/blob/76ef65d1a94618566ca25b5f3fb1b38e5c07aa06/TauCetiRoadmap/AnalyticNumberTheoryPartII/STATUS.md)

### 早期交付记录

以下各节按先后记录以前交付时的状态。同一缺口的最新进展见本轮核验表。


## 2026-12-11 §4.2 实际反射矩阵的局部消去与导子乘积

**全文尚未完成。** 本次沿用原始 TeX 的特征与平方类。对 §4.2 第 1217–1246 行，以下结论已接入工程默认入口。默认构建成功（20,316 个 Lake 任务，含缓存依赖）。严格审计命令为 `lake env lean -DwarningAsError=true Audit.lean`。审计列出的定理仅依赖 `propext`、`Classical.choice`、`Quot.sound` 三项基础公理。模形式附着等显式定理参数仍须单独检查。

- `frey_sReflectionMatrix_eq_sum_disjoint_odd` 在实际 Frey 曲线的中间反射矩阵中，同时筛去与辅助特征 ξ 具有共同奇分歧素数的特征。证明使用实际归一化导子、Fricke 特征值与完整删因子乘积的平移不变性。分歧奇素数处的椭圆多项式等于 1，其他删去处由局部平方比得到同构。该结论使用精确导子级的模形式附着。
- `frey_reflection_level_odd` 给出每个平方类的归一化导子 Q 的奇素数指数：好素数处为 0，坏素数处按 ξ 是否分歧分别为 2 或 1。`frey_reflection_level_mul_conductor_dvd` 证明每个保留的末次特征 χ 满足 Q·cond(χ) 整除 2¹⁵N²。在 2 处本工程验证 v₂(Q)≤12，足以给出统一常数。原文写出的更强数值 8 仍须补证。
- `jacobiReflectionEntry_left_uniform` 在 Re w=−ρ、0≤ρ≤1/4 上给出整个 Dirichlet 矩阵条目的界 Bδ(1+|Im w|)ᵏ cond(ψ)^(1/2+ρ) M^(ρ+δ)，k 对各特征、ρ、δ 一致。`frey_paper_entry_omitted_euler_left` 给出实际椭圆条目中删去 2N 上欧拉因子的商 ≤Kδ N^δ。在奇坏素数处商 ≤4，在 2 处商 ≤28（包括好约化情形）。将这些结果接入实际三次反射、汇总所有项得到 §4.2 的最终左边界，以及 GRH 分支，仍须完成。

**原文与当前主定理。** §4.2 上述消去经过了检查。式 (3.6) 在 0<X≤1/2 时对空集取最大值，已在 `MomentMaximumScope.lean` 证明；应用处已有 M(X)>0，足以选出正权重项。当前最直接的定理 1.3 入口仍需实际模形式附着，以及对导子无界、非整 j 的 Frey 曲线的一致留数下界。论文为这一分析步骤援引 Watkins。把文献中的完整对称平方 L 值、导子及删因子与本工程对象匹配，仍有实质证明工作。小导子分支和每条曲线的正性不能推出整族的一致估计。详细前提见下方“定理 1.3 仍有两个数学输入”。

## 2026-12-11 一般特征行、局部导子与小导子留数

**全文尚未验证完成。** 以下是对上一节次交付的更新。定理 1.3 的当前入口仍显式依赖实际模形式附着，以及在非整 j、导子无界的 Frey 家族上一致的留数下界。

- **§4.2 一般特征行的右边界。** `TateLevelFrickeForms.paper_character_right_of_large_sieve` 对论文实际构造的延拓证明：给定精确导子级模形式附着和 Heath–Brown 二次大筛，对任意 ρ, ε>0，所有 Frey 三元组和特征对 (ψ,ξ)，在整个 Re w≥1+ρ 上有 |Z(1/2,w;ψ,ξ)|≤C(ρ,ε)N^(1/2+ε)。`frey_character_right_series` 证明绝对收敛，`frey_character_right_continuation_eq` 将级数与消去极点后的整函数联系。辅助扭曲可在 2N 上分歧。证明使用可求和的 τ(m)^8/m² 控制平方部分。已有的标量界为 N^(1/4+ε)。GRH 版本和最终左边界尚未完成。
- **§4.2 局部特征和反射矩阵。** `primeComponentClasses` 取模数删去全部 p 因子后单位约化映射之核在平方类群中的像。`primeComponent_trivial_iff` 证明在该子群上平凡等价于 p 不整除对应 Dirichlet 特征的导子。`sReflectionMatrix_eq_sum_unramified` 据此精确筛去分歧特征，前提是乘子对这一子群平移不变。`frey_character_conductor_at_bad_prime` 则对曲线的实际辅助特征证明奇坏素数处分歧时 v_p(Q)=2，不分歧时 v_p(Q)=1。对实际乘子证明上述不变性并结合各局部因子，仍须完成。
- **平方类群的规模。** `curveResidueClasses_card_bound` 用中国剩余定理证明 |G_S|≤8·2^r，其中 r 是 N 的不同奇素因子数。`curveResidueClasses_card_subpower` 由此得到论文使用的 |G_S|≤Cδ N^δ，Cδ 与曲线无关。
- **§4.2 的精确中心值展开。** `twistAt_central_series_with_euler_ratio` 对所有与 2N 互素的奇基本判别式给出曲线的精确展开，保留可写出的有限欧拉因子商。在 D≡1 mod 8 且每个奇素数 p|N 满足 (D/p)=1 的子族，该商确为 1，扭曲的两个 L 函数在全平面相等。其他局部非分裂类仍需处理；根数为 −1 时已有中心值为零的结论。
- **引理 3.3 的 Frey 小导子分支。** `frey_residue_lower_small_adjoint_of_inertia` 用相容的 Artin 导子数据和奇坏素数处的完整惯性层证明 N 整除 2¹²N′。N′<142 时 N≤577536，Sturm 给出统一正留数下界。此证明消去了先前较强结论要求的 Steinberg 矩阵和特征零前提，数值界也随之变弱。将实际 Tate 模识别为所用的 Artin 数据，以及 N′≥142 的无界分支，仍是独立问题。

## 此前的式 (4.4) 与标量右边界

**全文尚未验证完成。** 这次补上了此前状态中“实际中心值到 Jacobi 平滑级数”和“分块求和到标量延拓”的步骤。定理 1.3 的额外前提见下文及 `SturmResidue.lean`。以下结论来自当前签名。

| TeX 位置 | 当前 Lean 定理 | 范围及前提 |
| --- | --- | --- |
| §4.2 第 1152–1192 行，式 (4.4) | `frey_character_dyadic_moment`，文件 `FreyDyadicMoment.lean` | 给定精确导子级的模形式附着和 Heath–Brown 二次大筛，对每个辅助特征扭曲 F、每个 D≥1、每个 ν>0，实际曲线中心值绝对值之和 ≤ Cν Q^(1/4+ν) D^(1+ν)。量词覆盖任意符合原文限制的有限子集，Q 是 F 的导子。证明包含 d 模 4 的两种符号，常数对 Frey 三元组、辅助特征和 D 一致。 |
| 第 1164–1174 行，平滑公式 | `widthOne_centralValue_eq_smoothed_series`，`canonical_twist_dyadic_moment` | 对实际构造的宽度一尖点形式证明精确中心值展开。转到曲线中心值时用坏素数因子商的任意小幂上界，重新分配 ν 后保留 (4.4) 的指数。论文写在曲线中心值上的逐项精确等式仍强于这条比较。 |
| 第 1194–1203 行，标量级数的右边界 | `TateLevelFrickeForms.paper_scalar_right_of_large_sieve`，文件 `FreyScalarRightMoment.lean` | 在同两项前提下，对每个 ρ, ε>0，在整个 Re w≥1+ρ 的半平面证明绝对收敛、和除以 2 等于原文的亚纯延拓，以及统一于 Frey 三元组和 Im w 的 C(ρ,ε)N^(1/4+ε) 界。这里没有另行假设扭曲中心值的一阶矩。一般向量行所需的 N^(1/2+ε) 界和 GRH 版本仍须证明。 |
| 第 1220 行附近，左边界的消去 | `sReflectionMatrix_eq_sum_trivial_on`，文件 `FreyReflectionCancellation.lean` | 若椭圆反射乘子在一子群的平移下不变，矩阵和中对该子群非平凡的特征严格消失。要得到原文的完整左边界，仍须在实际平方类群上识别各坏素数的子群、证明算术乘子的不变性并组合局部估计。 |
| 引理 3.3 的小对称平方导子分支，限 Frey 家族 | `frey_residue_lower_small_adjoint_of_steinberg`，文件 `FreySmallAdjoint.lean` | 给定相容的 Artin 导子数据，以及每个奇坏素数的特征零 Steinberg 惯性层，证明 N² 整除 2²⁴N′。故 N′<142 时 N≤49152，Sturm 界给出统一的 κ 下界。把实际 Tate 模的惯性作用识别为该层仍是数学输入。此论证没有覆盖 N′≥142。 |

**对原文的判断。** 式 (3.6) 的空支撑问题和应用处所需的正矩见下文。式 (4.4) 的曲线、两个符号、导子幂和一致量词已逐个接通。工程另外需要导子级模形式附着和大筛的 Lean 证明。原文引用的外部定理没有因此变成作者新提出的假设。对定理 1.3，除假设 1.1、1.2 外，当前入口仍要求实际模形式附着，以及导子无界的非整 j Frey 家族上一致的留数下界。各曲线分别具有正留数不足以给出这个一致性。

## 此前的二次大筛、凸性与有界扭曲代表元

全文仍未验证完成。下面是继首次 TeX 核验后接入默认构建的证明。

**§4.2 中心值比较的后续进展。** 以下大筛条目记录的是证明平滑 Jacobi 和时的进度。在此基础上，`characterTwist_eq_incomplete` 已将比较提升到全平面的删因子恒等式。`TwistCentralValueComparison.lean` 证明对所有正模数 M、Dirichlet 特征和实际曲线，被删的特征扭曲因子与椭圆因子在 1 处的商至多为 Kδ M^δ。对 d≡1 mod 4 且 |d| 无平方因子的曲线扭曲及具有相应特征扭曲 Fourier 系数的宽度一尖点形式 g，给定导子级模形式附着后得到 |L(E^(d),1)|≤Kδ (2N_E)^δ |L(g,1)|。因此对这个比较上界，缺失的坏素数局部控制已经补齐。整个 (4.4) 还需将特征扭曲形式 g 在级 N|d|² 的 Fricke 方程转成使用同一 Jacobi 系数的平滑公式、组合两种符号的扭曲，并补齐 Heath–Brown 大筛本身。文中中心值的精确等式强于这里证明的带任意小幂损失的比较不等式。

- **§4.2 二次大筛的应用。** `QuadraticSieveMoment.lean` 使用显式命题 `HeathBrownQuadraticLargeSieve` 作前提。在实际曲线的系数上分解正整数 n=2^j a²r，按 (j,a) 重排有限和，应用 Cauchy 不等式以及系数平方和与权重界，并吸收对数。结果是奇无平方因子行 D≤d<2D 上的部分和界 Cε(Dx)^ε√(D(D+x))，允许原文要求的互素和符号限制。`QuadraticSieveSmoothing.lean` 对随 d 变化的指数核作分部求和，验证积分、无穷和、H=D√Q 的缩放和 ε 的选取，得到同一 Jacobi 级数族在 (4.4) 中的 Q^(1/4+ν)D^(1+ν) 界，常数只依赖 ν。尚缺 Heath–Brown 大筛本身，以及从实际扭曲中心值到此 Jacobi 级数的比较，特别是好素数范围之外的局部因子。现有 `frickeTwistForm_center_order` 比较中心消失阶，不能单独给出中心值大小的比较。
- **命题 3.5 的右边界。** `UniformCentralConvexity.lean` 从平滑公式与全 Hasse–Weil 系数界证明，给定导子级的 Fricke 模形式附着，所有有理椭圆曲线满足 |L(E,1)|≤Cδ N^(1/4+δ)。`FreyRightOuterBound.lean` 给出实际 Frey 标量级数在 Re w=7/4 上的统一 N^(1/4+δ) 界。一般曲线与全部辅助特征行的外边界、左边界组装和无限族的逆向蕴含仍需完成。
- **引理 3.3 及定理 3.1。** `AdjointTwistComparison.lean` 比较删因子后的伴随函数在 1 处的值。若 E 存在无平方因子的二次扭曲参数 u，满足 |u| 整除 2N_E 和 N_{E^(u)}≤B，则得到对整族统一的 κ_E≥c(B,δ)N_E^(−δ)，这里给定导子级模形式附着。再给定假设 1.2 即得该家族的统一小扭曲结论。落实原文 N′<142 时仍须证明这样的代表元存在；N′ 是对称平方导子。此步骤未覆盖大 N′ 分支。
- **备注 4.2。** `FreyShafarevich.lean` 已证明固定 j 值仅对应有限多个本原正整数 Frey 三元组。给定固定有限素数集外好约化曲线的 Shafarevich 有限性即可推出有界导子三元组有限；该文献输入与引理 3.3 的小导子论证共用。工程也保留原来的 Roth–Ridout 归约。这两条路线所用的深定理都未在此工程完成验证。

## 首次对原始 TeX 的核验

收到的 `LiLiuZhai ABC.tex` 的 SHA-256 为 `4eb8294607dd0a1e2820a1ae3476e0139bbee886b769f186ae3fcee432f9b28b`。下文行号按这份文件计算。全文尚未验证完成。项目尚无仅以原文假设 1.1 与 1.2 为数学前提、直接得到 abc 的 Lean 定理。

**一处可以复现的适用范围遗漏。** §3.1 第 714–724 行取任意正的 X，再在式 (3.6) 写正权重项的最大值。取 X=1/2，由支撑条件必须有 1≤|d|m²<2X=1，故最大值对应的集合为空。一般地，所有 0<X≤1/2 均如此。`MomentMaximumScope.lean` 对实际求和指标证明了这条空集结论，并证明了正矩版本：若权重非负，权重总和至多 B>0，矩 M>0，则存在正权重项，值至少为 M/B。原文第 844 行使用 (3.6) 前已经得到 M(X)≥κ_E X/2>0，因此给 (3.6) 加上 M(X)>0 即可覆盖实际应用。这里不影响定理 3.1 的选扭曲步骤。

**引理 3.3 的文献和量词。** 第 790–801 行使用的 N′ 是完整对称平方的导子。Watkins 引理 3.4 的下界为 N′≥142 时 L(1,Sym² E)≥0.033/log N′，包括复乘情形。原文一并引用的 N′≤N² 出现在 Watkins §3.1 的证明中。完整值到删因子值所乘局部因子的方向一致。N′<142 时，原文用特定的全局二次扭曲取得固定有限素数集外的好约化，再用 Shafarevich 有限性。已有固定椭圆曲线导子范围的 Sturm 证明不能直接用于有界 N′ 下的所有曲线。

| TeX 位置 | 新接入的 Lean 结果 | 证明覆盖的范围 |
| --- | --- | --- |
| 引言第 277–282 行 | `GeneralizedFermat.lean` | 从工程定义的 abc 推出固定 1/p+1/q+1/r<1 时，两两互素的正整数广义 Fermat 解只有有限多个。 |
| 第 794 行 | `TexWatkinsInertia.lean` | 奇素数处，在明确的野惯性 p 群像和驯惯性商稠密生成元前提下，证明非平凡二次特征的唯一性及扭曲后相应惯性作用平凡。实际 Tate 表示和全局扭曲仍须接入。 |
| 命题 3.5 第 967–1007 行 | `RankinOuterEuler.lean`、`RankinOuterElliptic.lean`、`RankinReflectionBounds.lean` | 对 Re w=−3/4 证明 Dirichlet 删因子商的一致界和椭圆反射乘子的 C Q^(5/4)(2N)^(3/2+δ)(1+abs(Im w))^k 界。k 与曲线无关。还证明了给定向量函数方程时三次反射使用同一 w，以及有限特征矩阵的逐项界。椭圆乘子的精确高度指数 5/2 和对无限族统一完成反向蕴含仍待接通。 |
| 备注 4.2 第 1103–1118 行 | `Remark42PaperSum.lean` | 论文的完整有限求和与任意有限子族上界等价，保留严格上界 0<abs(d)<N^u、对 2N 互素和有理点群有限条件。 |
| §4.2 第 1163、1182、1188 行 | `FullCoefficientBound.lean`、`SieveDecompositionWeight.lean` | 由实际 Hasse–Weil 欧拉因子推出所有 n 的 abs(a_n)≤τ(n)√n，再证明任意 b≥1 时，正整数 br≤x 上任意有限子集的 Σ abs(λ_E(br))²/r ≤ C_ε x^ε。常数与 E、b 和子集无关。分解 n=2^j a²r 后求和权重贡献至多 (1+log x)/(1−2^(−1/2))。式 (4.4) 还需要 Heath–Brown 的二次特征大筛以及到实际扭曲和的推导。 |

**主结论的范围。** 假设 1.1（第 291–294 行）同时要求对中心值非零曲线的 BSD 精确公式和秩零 Goldfeld–Szpiro 界，其常数对曲线一致。定理 1.3 在该假设及双 Dirichlet 级数的假设 1.2 下给出 abc。§4.2 中对所有二次扭曲的 GRH 用于单个扭曲的中心值上界，文中由此得到 θ=1/2，连同假设 1.1 给出指数 2+ε。一般的 θ=7/8 连同假设 1.1 给出 11/4+ε。由边界输入到这两个指数的插值在 `FreyBoundaryInterpolation.lean` 中；给定 GRH 得到所用 Chandee 估计及所有一致边界仍缺 Lean 证明。

## 定理 1.3 仍有两个数学输入

`SturmResidue.lean` 的 `theorem1_3_of_eventual_incompleteAdjoint_lower` 是当前前提最容易检查的入口。它需要给定实际有理椭圆曲线在 Tate 导子级的权二尖点形式附着 `F : TateLevelFrickeForms`。除了论文假设 1.1、1.2，还需证明对每个 δ > 0 存在 B 和 b > 0，使得当非整 j 的 Frey 曲线满足 N > B 时，有 κ ≥ b N⁻ᵟ。这里的 κ 是通过实际双 Dirichlet 级数得到的不完全伴随留数。工程证明了每条曲线的 κ 为正，也证明了每个固定导子范围内的一致正下界。B 趋于无穷时的估计仍缺证明。

`FreyStripMain.lean` 的 `theorem1_3_of_frey_symmetric_powers_strip` 给出另一条入口。它使用与好约化和乘法约化处系数匹配的新形式，由已有证明补上加性约化处的系数。该入口在非整 j 的 Frey 家族要求局部 Artin 作用、剔除处的伴随因子和有限反射乘子恒等式，并在对称平方导子 Q ≥ 142 时要求四次对称幂的局部算术数据、右半平面延拓、重叠带反射与固定竖条增长。满足这些输入时，Lean 推出所需留数下界。工程尚未为实际曲线构造这些输入。论文定理 3.1 对任意有理椭圆曲线陈述，小导子或 Frey 家族的证明也未消除该一般性结论的输入。原文引用的 Watkins 显式常数 0.033 的完整前提仍见旧版接口。

## 此前补入的结果

- 第 19 页的中心值展开已经在 `RationalFrickeForms.centralValue_eq_smoothed_series` 中证明。给定匹配全部系数的权二 Fricke 尖点形式，令 η 为其 Fricke 特征值，N 为导子，则 L(E,1) 等于 (1−η) 乘以 ∑ aₙ exp(−2πn/√N)/n。证明在缩放后的虚轴高度 1 处分开 Mellin 积分，利用 Fricke 变换处理下半段，再以绝对收敛逐项积分。应用到 E 的二次扭曲即可得到以扭曲自身系数表示的中心值。式 (4.4) 对整族扭曲的二次大筛估计仍缺证明。
- 关于 (3.7)，`incompleteAdjoint_lower_right_explicit` 给出对全部 h>0 的显式界 |L⁽²ᴺ⁾(1+h,Sym² E)| ≥ h/(1+h)，假设同一导子级模形式附着。其证明用 ζ 与不完全伴随函数乘积的非负 Euler 系数，以及 ζ(1+h) ≤ 1+1/h。右侧趋于零，尚缺对 h=0 且 N 无界时的留数估计。
- 命题 3.5 的 `proposition3_5_of_finite_range` 对曲线像集有限的任意指标族证明双向蕴含。有限族允许在 |t|≤1 对各曲线的连续函数取共同上界。无限族的逆向仍需要对导子一致的控制。另有 `norm_incompleteL_le_of_one_lt`，对每个 σ>1，给出所有容许扭曲在 Re s≥σ 的共同上界，要求 2N 以外均为好约化。
- 对备注 4.2，`AbcTriple.ridout_product_bound` 在固定素数支撑下证明了局部逼近误差乘积 ≤ 8/c³。`AbcTriple.finite_triples_of_ridout` 将三元组有限性归约到指数 5/2 的 Roth–Ridout 有限性。当前固定版本还未接入该上游定理，试编其依赖时包括 `mulVec_extend_zero` 和 `norm_compLp_of_isometry` 的声明未能解析。

`remark42_bounded_conductor_of_ridout` 已把上述归约接入备注 4.2。由 rad(abc) 整除两倍 Frey 导子，有界导子将素因子限制在固定有限集合中。取该集合上的 Roth–Ridout 有限性，即可推出对每个 B，导子小于 B 的本原正整数三元组只有有限多个。

## 此前已接入的证明

| 原文位置 | 已验证的数学内容 | 当前边界 |
| --- | --- | --- |
| (3.7) 及定理 1.3 | 对每个固定 B，在已有模形式附着下，所有 N ≤ B 的曲线具有共同正留数下界。Sturm 界把固定级的形式区别化为有限多个整数 Fourier 系数，椭圆系数的统一立方界使有限个位置各自只取有限多种值。相同级别和好素数迹给出相同 Euler 因子，解析唯一性将相等传至留数。 | 对大 N 的一致下界及模性附着存在性仍为输入。 |
| Watkins 辅助函数 | 从四次对称幂在 1/2 ≤ Re s ≤ 2 上的指数型增长、右方 Euler 乘积与已知因子，推出完成函数需要的圆盘增长。Steinberg 幺幂模型中证明了对称幂惯性不变量、tame 导子余维与 Frobenius 作用。 | 将具体曲线的局部表示接入该模型以及上述延拓与反射仍待证明。 |
| 命题 3.5 | 对 t ≠ 0 证明了 1/ζ(1+it) 的十四次多项式界。通过实际删因子和中心值公式得到 `hypothesis34_of_hypothesis12`。 | 逆向在 `hypothesis12_iff_hypothesis34_of_outer_bound` 中仍使用 (3.18)，即 Re w = -3/4、7/4 两线上对曲线一致的外边界估计。 |
| 备注 4.2 | 在论文的矩估计和留数下界下，固定 T 可使 m ≤ T 的部分保留至少 κX/2。有限窗口内的扭曲和与平均 Sha 假设给出 c^(1/2−δ) ≪ N^(1/2+(3+u)δ)，再取 δ 推出 abc。最简分数对 (a/c,b/c) 把有界导子三元组单射到固定有限素数集的有理 S-单位方程解。 | 见 `remark42_of_sUnits_and_average_sha` 的签名。实际入口仍使用有理 S-单位方程有限性、非零中心值推出有理点群有限、模形式附着和一致留数下界。BSD 等式、平均 Sha 界和 Lindelöf 界是该变体所用的假设。 |
| §4.2，第 19 页 | 对无平方因子且其绝对值整除 2N 的 d，证明 N_d 整除 2¹²N·abs(d)。这给出任意辅助特征扭曲 Q ≤ 2¹³N² 和两个符号扭曲 Q ≤ 2¹²N。 | Heath–Brown 二次大筛产生的 (4.4)、GRH 所给的中心值估计及对曲线一致的反射矩阵外边界仍有缺口。 |

## 复核

在含 `lakefile.toml` 的目录执行以下命令。固定 Lean 4.36.0，Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --verbose AbcLFunctions.SturmResidue
```

`lake-build.out` 记录默认构建，`audit.out` 打印主定理签名和受审计声明的公理。运行使用固定版本的已编译依赖。Lean 基础公理审计与定理签名中的数学前提需要分别查验；后者在 `#check` 的输出中。
