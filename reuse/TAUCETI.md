# TauCeti 的 Hasse 界与 Tate 算法

`TauCeti/` 收录 TauCeti 提交 `5cdecf40e99d5a5ad0833afff31f5b007d68a149` 中三个
入口的传递导入闭包。`HasseBound` 的闭包有 392 个模块，`FreyCurve.Conductor` 和
`TateAlgorithm.LocalIndex` 合计有 55 个模块，三者并集共 441 个模块。
`MinimalModel.GlobalExistence` 加入 5 个额外依赖模块，供 `FreyMinimalModel.lean`
证明有理数域上的最小判别式与全局最小模型的对应。`Tamagawa.Product` 从
TauCeti 的 `dffea2d170346455954ed73ebbc11f4c6bc51ba6` 版本移植，共加入 47 个
模块，并更新 5 个已有模块，分别在 `Weierstrass.lean`、`Henselian/Basic.lean`、
`LocalRing/QuadraticDoubleRoot.lean`、`TateAlgorithm/Terminal.lean` 和
`TateAlgorithm/LocalIndex.lean`。两处适配修改位于 `Henselian/Basic.lean` 与
`Projective/Prime.lean`，分别使用当期 Jacobson 接口及补足 `neg_dvd` 的参数。
后一个固定版本的 GitHub ZIP 的 SHA-256 为
`5875536396a179480fdc566f52deba7d31251fa84f7b0e1e0d1fe696d1b7f0cc`。
[Tamagawa 源码](https://github.com/TauCetiProject/TauCeti/tree/dffea2d170346455954ed73ebbc11f4c6bc51ba6/TauCeti/AlgebraicGeometry/EllipticCurve/Tamagawa)

上述导入共 494 个 TauCeti Lean 模块，包括单独导入的 Dirichlet 特征导子模块。
权二新形式的证明另引入 93 个模块，使本目录达到 587 个。另有 132 个新模块位于
`TauCetiLFunction/`，两处的分配对应 Lake 的模块路径。[新形式的来源及适配记录](TAUCETI-LFUNCTION.md#weight-two-newforms-at-the-tate-conductor)
源码附原始 Apache 2.0 许可证。初始固定版本的 GitHub ZIP 的 SHA-256 为
`65908423dda3e4f4823665aa09351ab33d8606c1100567de12ca8f4936ff7b59`。
[固定提交](https://github.com/TauCetiProject/TauCeti/tree/5cdecf40e99d5a5ad0833afff31f5b007d68a149)

固定 Mathlib 版本上的移植包括补全多项式投影的类型，使用当期的 Jacobson、估值关系与多线性映射
接口，以及消解与 Mathlib 椭圆分割序列声明的重名。`HasseSatakeVerified.lean` 通过
`WeierstrassCurve.hasse_bound` 证明有理椭圆曲线的实际 Euler 系数满足 Hasse 界，并构造
`CurveInvariants.satakeData`。

`FreyTateBridge.lean` 用 Tate 终止条件计算了 Frey 二次扭曲在奇素数的 Ogg 指数，
并证明素数 2 处的指数不超过 12。对非零无平方因子的扭曲参数 \(d\)，
若 \(N\) 和 \(N_d\) 是算法导子的范数，则有以下整除关系。

$$
N \mid 2^{12}\operatorname{rad}(abc),\qquad
N_d \mid 2^{13}N|d|^2.
$$

该适配还证明 Tate 算法所给的局部指标乘积对最小判别式满足任意正幂上界。
`FreyEstimates.of_tateComparisons` 将剩余的接口归约为两条等式，分别比较论文中 Frey
扭曲的导子和 Tamagawa 乘积与 Tate 算法的对应值。

通过 Lake 复核 Hasse 界、Tate 闭包及两个约化适配定理。

```sh
lake build +TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound TateBridges +AbcLFunctions.FreyMinimalModel
lake build +TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Product +AbcLFunctions.FreyGeometricTamagawa
```

`FreyGeometricTamagawa.lean` 使用完备局部域上的点群指标 `[E(F) : E₀(F)]`。
局部 Tamagawa 数在最小判别式之外等于一，在最小判别式的素因子处至多是判别式的相应指数。
`rationalGeometricTamagawaProduct_eq` 将这些局部数的乘积识别为 TauCeti 的 `tamagawaProduct`。
其中两条估值等价引理改编自 `03c4c8828bb4e0589439c3e06b32e9cb9893cc30`。
以这个乘积定义 BSD 的 Tamagawa 因子后，`FreyEstimates` 只需导子比较。
[等价估值源码](https://github.com/TauCetiProject/TauCeti/blob/03c4c8828bb4e0589439c3e06b32e9cb9893cc30/TauCeti/AlgebraicGeometry/EllipticCurve/Tamagawa/Local.lean)
上游的导子由 Tate 算法计算的 Ogg 指数定义，与曲线 L 函数所用的 Artin 导子的比较仍待证明。
