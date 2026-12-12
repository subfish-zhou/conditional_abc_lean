# PaperLib 的精确导子级模性

本目录把 PaperLib 的 `WeierstrassCurve.isModular_at_conductor` 接到 ABC 工程所用的 Fourier 系数、Tate 导子和 Fricke 作用。PaperLib 固定在 `7308d778fb017668cbed66cd6ebb2cd693f6d181`，其 TauCeti 版本为 `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`。原定理给出每条有理椭圆曲线在精确导子级上的平凡特征正规化权二新形式，并匹配所有 Fourier 系数。[上游定理](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/ModularityLifting/EllipticModularityCorollaries.lean#L544)

在主工程目录、Lean 4.36.0 及 Python 3.11 或以上版本下运行以下命令。

```shell
lake build
lake env python reuse/paperlib/check_paperlib.py
```

`NativeFricke.lean` 和 `ExportNativeSlice.lean` 分别给出原生端的推论和证明导出程序。`native-fricke.ndjson.gz` 包含导出得到的 3,188 个上游声明，解压后 SHA-256 为 `fbb071db4123edb89ec6222d15b56cca81542477f9cccef9f590a4e8e314cc91`。两个 TauCeti 版本存在同名而定义不同的对象。`ImportNativeSlice.lean` 比较类型和定义，为有差异的对象另用命名空间，并用本地内核检查加入的声明。导入后，`PaperModularity.lean` 在 ABC 的环境里构造模形式并打印两个论文推论的类型及公理，脚本随后调用官方 `leanchecker` 重放该模块。[本机复验记录](verification.out)

预先编译了固定版本的上游库以后，也可向同一命令传入 `--paperlib-lib <PaperLib 的库目录> --tau-lib <对应 TauCeti 的库目录>`，直接从原生模块重新生成导出。两者须使用 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。可选的 `--export <文件>` 写出并在空环境中检查含公共依赖的完整导出。本次同时复验了默认命令和 `--export`。包含 `forms`、`paper_theorem3_1`、`paper_theorem1_3` 及其传递依赖的导出为 1,473,187,298 字节，官方 `leanchecker --from-export` 从空环境接受了该导出。[完整依赖的内核重放](verification.out)

审计显示，除 `propext`、`Classical.choice` 和 `Quot.sound`，还有 `exists_finset_j_not_isStronglyHilbertModular_of_isTotallyReal.megatheoremAx`。上游用 `megatheorem` 将强 Hilbert 模性登记为外部定理。此分支的定理 1.3 仍显式要求 `WatkinsLowerAboveThree`、假设 1.1 和假设 1.2。主工程的三公理审计与本分支的审计各自记录。[上游公理声明](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/ModularityLifting/HilbertEllipticModularity.lean#L204)
