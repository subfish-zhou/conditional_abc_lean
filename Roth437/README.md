# 备注 4.2 的有理数有限性定理

对任何有限素数集 `S`，满足 `a+b=c` 且 `abc` 的全部素因子属于 `S` 的两两互素正整数三元组只有有限多个。终点是 `AbcLFunctions.AbcTriple.finite_primitive_triples_of_primeSupport`。定理只量化 `S` 并要求其元素为素数。

`RationalMultiplaceRoth.lean` 直接应用 Tau Ceti 的 `NumberField.finite_setOf_prod_min_one_le`，取基域和扩域均为有理数，各绝对值的延拓取恒等。`PrimitiveTriples.lean` 采用主工程的三元组定义、完整的 `SUnitRidout` 证明及有理数地方和高度的归一化，取逼近指数 `5/2`。源代码保留了对三元组和有理数各处的具体量词。主工程 `Remark42SUnits.lean` 已证明有界 Frey 导子的三元组包含在某个这样的有限集合中。

这个包使用 Lean 4.37.0-rc1，Tau Ceti 提交 `7b3756870dafe2595ad49afcfcfc998c7cd47c2f`，Mathlib 提交 `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`。主工程的工具链为 4.36.0，两版本的 `.olean` 不能直接链接。两个工程中的 `AbcLFunctions.AbcTriple.RationalMultiplaceRoth` 定义使用相同的命题。主工程保留一个显式定理参数，供在同一工具链中实现这一步。

## 复验

在本目录运行以下 PowerShell 命令。Lake 从 `lean-toolchain` 选择编译器，从 `lake-manifest.json` 恢复精确版本。Mathlib 的缓存命令会下载并展开依赖，首次运行需要联网。Tau Ceti 的 883 个源模块构成此处目标的上游导入闭包，使用编译缓存可加快此步骤。

```powershell
lake exe cache get
lake build
lake env lean -DwarningAsError=true RationalMultiplaceRoth.lean
lake env lean -DwarningAsError=true PrimitiveTriples.lean
```

要选用本次验证实际使用的 Tau Ceti 公开缓存，在第一条与第二条命令之间执行

```powershell
$rothConfig = Join-Path (Get-Location) '.lake/roth-cache.toml'
@'
cache.defaultService = "tauceti-public"
[[cache.service]]
name = "tauceti-public"
kind = "s3"
artifactEndpoint = "https://cache.taucetiproject.org/artifacts"
revisionEndpoint = "https://cache.taucetiproject.org/revisions"
'@ | Set-Content -Encoding utf8 $rothConfig
$env:LAKE_CONFIG = $rothConfig
$env:LAKE_RESTORE_ARTIFACTS = 'true'
lake cache get --package=TauCeti --service=tauceti-public --repo=TauCetiProject/TauCeti --rev=7b3756870dafe2595ad49afcfcfc998c7cd47c2f --mappings-only
```

本次在锁定版本恢复上游产物后，Lean 从源文件检查本包的两个模块。两个终点的 `#print axioms` 输出存于 `audit.txt`。这份记录区分上游缓存恢复与本包的源码检查。

## 连到实际导子和备注 4.2

在包含上级 `AbcLFunctions/` 和 `reuse/` 源目录的发行工程中，从本目录运行

```powershell
python prepare_integration.py
lake build IntegratedRemark
```

`prepare_integration.py` 根据源文件的导入关系，将 41 个上级工程模块写入本包的 `.lake/remark-sources`。其中包括 `Curves`、`SUnitRidout`、`FreyTateBridge`、`Main`、`Remark42Tail` 和 `Remark42Height`。三个文件需要版本适配：复数幂引理改名，有限枚举改用逐项穷举，Tate 算法的局部化模块和 Ogg 指数引理在上游有改名及参数次序变化。脚本还从上级 `RidoutRationalPlaces.lean` 提取对实际有理数地方和高度的比较证明，接到本包从 Roth 定理得到的有理数实例。所有文件可由发行版源码重新生成。

`finite_frey_triples_of_bounded_algorithmicConductor` 证明，对每个实数 `B`，实际 Tate 算法导子小于 `B` 的 Frey 三元组只有有限多个。`remark42_abc_of_average_sha_algorithmicConductor` 将该证明代入上级源文件中的 `remark42_abc_of_average_sha`，结论为同一次构建中的 `AbcConjecture`。它保留该定理的双 Dirichlet 级数、第一矩、Lindelöf、Frey 估计、BSD、秩零、平均 Sha 和留数下界输入。一般不变量族的导子须与实际 Frey 导子相同，主工程的 `TateLevelFrickeForms.bsdInvariants` 按定义满足这一等式。

发行版生成的 42 个源文件与复验工程中的对应文件逐一通过 SHA-256 比对。`integrated-audit.txt` 记录 `lake build IntegratedRemark` 的最终结果，以及两个定理各自的公理依赖。Lake 使用了锁定版本的上游缓存，显示的 12,949 是目标依赖图中的作业数。

## Lemma 3.3 的实际局部 Artin 导子与二次扭转

在同一锁定版本下运行 `lake build TateInertia`。对奇剩余特征的非阿基米德局部域、坏约化椭圆曲线及异于剩余特征的素数 ℓ，`WeierstrassCurve.uniformizer_completedSquare_good_of_tame_conductor_zero` 证明：若真实对称平方 Tate 模的惯性不变空间在 ℚℓ 上维数为三（即其驯导子指数为零），按任意素元 π 扭转后，方程 `(0, π b₂/4, 0, π² b₄/2, π³ b₆/4)` 的极小模型有好约化。这一公式逐项对应上级工程 `AbcLFunctions.completedSquareTwist`。

证明从曲线在代数闭包上的实际 ℓ 幂挠点构造 Tate 模和整基，在该基上写出对称平方，证明满维不变空间迫使原惯性像包含于 `{I,-I}`。真实惯性群的野惯性为 pro-p，驯惯性商为 procyclic，从而其非平凡连续二次特征唯一。`K(√π)` 在证明内构造，赋值的奇偶性证明它分歧。其扭转作用逐级抵销惯性后，用 Néron–Ogg–Shafarevich 判据得到好约化。

`tate-inertia-audit.txt` 记录 Lake 构建结果和本模块全部公开定义、定理的传递公理。验证使用上游缓存。主工程的 `CurveArtinConductors` 还需要能够识别真实 ℓ 进惯性不变空间的比较定理；`ArtinRealizationCounterexample.lean` 中给出的反例说明现有字段不足以得到该比较。
