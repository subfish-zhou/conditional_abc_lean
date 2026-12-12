# Heath–Brown 二次大筛

本目录收录 `openai/math` 提交 `231fff3d84657fd4e36282e32c099d048bbe6b68` 中 `OAI.NumberTheory.Ostmann.QuadraticSieveHeathBrown` 的 255 个 Lean 源文件。上游使用 Lean 4.34.1。原许可证见 `LICENSE`。[原定理](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/Ostmann/QuadraticSieveHeathBrown.lean)

移植到本工程的 Lean 4.36.0 时，六个源文件调整了证明或适配 Mathlib 接口。它们是 `QuadraticSieveDualAggregateZeroLargePartition`、`QuadraticSieveGaussEvaluationParameters`、`QuadraticSieveGaussEvaluationPeriodic`、`QuadraticSieveGaussEvaluationRoots`、`QuadraticSieveSquareIntegralBoundary` 和 `QuadraticSieveSquareIntegralDamping`。

`AbcLFunctions.FreyHeathBrownVerified` 把大筛应用到 $D\le d<2D$ 和 $r\le U$ 的任意允许子集，允许任意复系数。固定提交和本工程使用同一个 Jacobi 符号 $(r/d)$。取整后适配损失为 $2^{1+\varepsilon}$。从主工程运行 `lake build +AbcLFunctions.FreyHeathBrownVerified:olean` 可编译大筛及 §4.2 的推论。[论文入口](../../AbcLFunctions/FreyHeathBrownVerified.lean) · [公理审计](../../audit.out)
