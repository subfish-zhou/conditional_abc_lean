# 复用的复分析证明

## Bochner 管域定理

`lean-SCV/` 包含公开项目 bjbraams/lean-SCV 在提交 `8e67c93adb9342d922c06bf1fbe5301a98847c0e` 的 Bochner 定理及其依赖，共 31 个模块。上游许可证随附于该目录。GitHub 原始 ZIP 的 SHA-256 为 `065b01546ed4c2c56fd02cc13e5b369b27d5d0d9e9c6204d11fd86acd563033c`。[固定提交](https://github.com/bjbraams/lean-SCV/tree/8e67c93adb9342d922c06bf1fbe5301a98847c0e)

`BochnerBridge.lean` 把上游定理转为本工程 Lemma 2.1 所用的中心化坐标。由此可将 Bochner 延拓代入四次反射定理。`CharacterFamilyClassData.lean` 对实际两特征向量实例化这条延拓与增长定理。椭圆侧所需的指定级模性及互素扭曲根数公式见工程根目录的 `DEPENDENCIES.md`。

默认工程完成 `lake build` 后，可用下列命令检查上游闭包及适配定理。该命令使用已安装的 Python 3。

```sh
lake env python reuse/check_bochner.py
```

## Watkins 估计使用的 Hadamard 圆盘引理

`ConditionalGoldbach/Proofs/` 收录五个通用复分析模块，来自 subfish-zhou/conditional-goldbach-lean 的固定提交 `c55db645f3b4aed00374fe4aa1fcee2428c88c4b`。文件与该提交的 `formalization/ConditionalGoldbach/Proofs/` 源码逐一核对，仅忽略换行格式。`WatkinsHadamard.lean` 在圆心 2 应用对数导数的有限零点逼近，利用函数方程配对两个实零点，并令半径趋于无穷。[固定源码](https://github.com/subfish-zhou/conditional-goldbach-lean/tree/c55db645f3b4aed00374fe4aa1fcee2428c88c4b/formalization/ConditionalGoldbach/Proofs)
