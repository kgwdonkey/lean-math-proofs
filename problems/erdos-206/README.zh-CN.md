# 在最优埃及分数下逼近中指定贪心失败的位置

本项目给出一个受 Erdős #206 启发的独立加强命题。没有在公开题库认领或提交。它的目标是指定每一次局部贪心扩展的成败。原问题的测度结论和单个显式非最终贪心例子已有先例。这里没有声称解决此前开放的完整编号题，也无法通过文献检索保证优先权。

## 用 Lean 复核

需要 Lean 4.19.0 和对应的 mathlib4 v4.19.0。解压后进入含 lakefile.toml 的目录，在已安装 elan 和 Git 的终端执行以下命令。首次运行会下载依赖。

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true -o PrescribedFailures.olean PrescribedFailures.lean
lake env lean --run Replay.lean
```

若已有相同版本的 Mathlib 项目，也可将两个 Lean 文件放在项目根目录，执行最后两条命令。核心证明只需要 PrescribedFailures.lean。Replay.lean 额外把编译产物的安全、非 partial 声明在只加载依赖的新环境中重放。它使用同一 Lean 内核，不构成独立内核验证，也不重放整个 Mathlib。verification.txt 记录对本次源码的编译、五项公理检查与重放结果。此次测试用已配置好的 Lean 搜索路径直接加载 Mathlib，未从空目录重新拉取一遍 Lake 依赖。

## 命题

对 $0<x<1$，令 $R_k(x)$ 为严格小于 $x$ 的、分母为互异正整数的 $k$ 个单位分数之和的最大值，约定 $R_0=0$。固定一个达到 $R_k(x)$ 的分母集合。向其中加入使总和仍严格小于 $x$ 的最小未使用正分母所对应的单位分数。若新值等于 $R_{k+1}(x)$，则称第 $k$ 步成功。每一步都从该阶的全局最优值出发。

**定理**　任取正整数集合 $F$，假设 $F$ 不含相邻整数。存在 $0<x<1$ 的 Liouville 超越数，满足下列结论。

- 每个 $R_k(x)$ 均有达到最大值的分解。
- 若 $k\notin F$，存在同一正整数 $d$，使每种最优分解都能按贪心规则添加 $1/d$ 后达到下一阶最优值。
- 若 $k\in F$，差 $R_{k+1}(x)-R_k(x)$ 甚至不等于任何单位分数。

这给出了充分条件。相邻两步能否同时失败不在本定理范围内。任意指定一串二进制数并只在奇数步读取，便得到互不相同的一族超越数。若 $F$ 可判定，有限阶段的递推只需要整数运算与对 $F$ 的有限次查询。

## 构造与证明

### 1. 分离引理

设 $q\ge 1$，$p\ge 0$ 为整数，定义

$$B(0,q)=q,\qquad B(k+1,q)=B(k,(k+1)q^2).$$

$B$ 随 $q$ 单调不减且至少为 $q$。设 $v$ 是至多 $k$ 个不同单位分数之和。下述两个结论分别对应 Lean 的 `gap` 和 `bounded_denominators`。

1. 若 $p/q<v<p/q+1/B(k,q)$，则其中某个真子集的和已等于 $p/q$。
2. 若 $v=p/q$，则所有分母至多为 $B(k,q)$。

证明对项数预算归纳。预算为零时直接成立。若 $p=0$，第一条可取空集，第二条只能有空集。剩下设预算为 $k+1$ 且 $p>0$。因 $v\ge1/q$，可找到一项 $1/a$ 满足 $a\le(k+1)q$。若 $1/a>p/q$，正差至少为 $1/(qa)\ge1/B(k+1,q)$，与两个情形均矛盾。故可删去这项，以 $(pa-q)/(qa)$ 为新目标。由 $B(k,qa)\le B(k+1,q)$，剩余和满足对应的归纳假设。第一条将删掉的项补回真子集，第二条再注意 $a\le qa\le B(k+1,q)$ 即可。

### 2. 用一项或两项推进

初始集合 $P_0=\varnothing$。在阶段 $r$，记

$$l=|P_r|,\qquad S_r=\sum_{d\in P_r}\frac1d,\qquad q=Q_r=\prod_{d\in P_r}d.$$

空积取 1。取奇数

$$a=A_r=2\big(4+B(l+1,q)+q^2+q^r\big)+1.$$

- 若 $l+1\notin F$，向 $P_r$ 加入 $a$。
- 若 $l+1\in F$，向 $P_r$ 加入 $2a-4$ 与 $2a+4$。

记所得集合为 $P_{r+1}$。这些分母均大于此前所有分母，因为 $a>q$ 且 $a\ge9$。定义 $x=\sup_r S_r$。两项情形的增量为

$$D(a)=\frac1{2a-4}+\frac1{2a+4}=\frac{a}{a^2-4}.$$

对 $a\ge9$，通分可得

$$\frac1a<D(a),\qquad D(a)+\frac1{2a^2}<\frac1{a-1}.$$

下一阶段满足 $Q_{r+1}\ge a$，故 $A_{r+1}-1\ge2a^2$。于是上端点 $U_r=S_r+1/(A_r-1)$ 递减，下端点 $S_r$ 严格递增。因而

$$S_r<x\le U_r,\qquad 0<x<1.$$

$Q_r S_r$ 是整数。对任意自然数 $n$，取 $r=n+1$，有 $Q_r>1$ 且 $0<x-S_r<1/Q_r^n$。这正给出 Liouville 性与超越性。

### 3. 为什么看似更巧妙的分解无法胜出

归纳证明 $S_r$ 的任何分解至少需要 $l$ 项。零阶段显然。假设当前结论成立。对任一至多 $l+1$ 项且位于 $(S_r,x)$ 内的和，分离引理给出一个真子集，其和等于 $S_r$。归纳假设迫使这个真子集恰好有 $l$ 项，外面只余一个单位分数。这个分数严格小于 $1/(a-1)$，故至多为 $1/a$。另一方面 $S_r+1/a\le S_{r+1}<x$。于是

$$R_l(x)=S_r,\qquad R_{l+1}(x)=S_r+1/a.$$

若阶段仅加一项，$S_{r+1}>S_r$，至少需 $l+1$ 项。若加两项，$S_{r+1}>S_r+1/a$，至少需 $l+2$ 项。这就把归纳传给了下一阶段。特别地，两项阶段的 $R_{l+2}(x)=S_{r+1}$ 由下一阶段的结论保证。

精确表示的分母界还保证，每一种达到 $S_r$ 的 $l$ 项表示均未用过 $a$。任何更小的正分母会使新和至少为 $U_r$。所以 $l$ 步对每一种最优表示均成功。

### 4. 为什么失败位置恰好是 F

两项阶段第二步的差为

$$D(a)-\frac1a=\frac4{a(a^2-4)}.$$

若等于 $1/d$，则 $4d=a(a^2-4)$。右侧为奇数，矛盾。每阶段的第一步都成功，第二步恰在预定失败时才出现。第零步成功，且 $F$ 不含相邻整数，故失败后的下一步也必是预定成功步。这涵盖所有自然数阶。不同的可行成败序列自然给出不同的 $x$。

### 5. 可直接核对的特例

若 $F=\{1,3,5,\ldots\}$，则 $A_0=15$，而 $P_1=\{26,34\}$。Lean 的 `first_failure` 还验证了

$$R_1=\frac1{15},\qquad R_2=\frac{15}{221}=\frac1{26}+\frac1{34},$$

$$\frac1{15}+\frac1{829}<R_2<x<\frac1{15}+\frac1{828}.$$

所以第一步贪心会取 $1/829$，恰比最优值少 $1/2748135$。此后每个奇数步均失败，见 `all_odd_fail` 与 `not_eventually_greedy`。

## 形式化入口与范围

| Lean 声明 | 作用 |
|---|---|
| Egyptian.Best | 证明最大值可以达到，并逐一控制所有合法候选 |
| Egyptian.GreedyStep | 至少一种最优表示能贪心延伸 |
| Egyptian.UnitJump | 相邻最优值之差为单位分数 |
| Egyptian.UniformStep | 同一最小分母对全部最优表示都有效 |
| Egyptian.prescribed_failures | 集合版本总定理 |
| Egyptian.prescribed_pattern | 布尔序列版本，绑定明确构造 target |
| Egyptian.injective_target | 可行的不同序列给出不同实数 |
| Egyptian.first_failure | 交替成败例子的具体算术验证 |

## 文献与优先权

- [Erdős Problems #206](https://www.erdosproblems.com/206) 及其[论坛](https://www.erdosproblems.com/forum/thread/206)。
- V. Kovač, [On eventually greedy best underapproximations by Egyptian fractions](https://arxiv.org/abs/2406.07218), Journal of Number Theory 268 (2025), 39–48。原测度问题已有解。
- Y. Shi, [A computable transcendental number without eventually greedy best Egyptian underapproximations](https://doi.org/10.5281/zenodo.23283007), 2026 年 10 月预印本及其 [Lean 项目](https://github.com/yuhangshi888/erdos-206-explicit-counterexample)。已有单个显式反例。
- [相关记录与先前工作汇总](https://erdosproblems.ai/wiki/problems/unit_fractions/E0206)。

截至 2026 年 12 月 28 日的检索，未找到精确指定任意互不相邻失败集合的同一结论。这里的加强问题由本次研究提出。形式化验证仅针对数学命题，不涉及文献优先权。
