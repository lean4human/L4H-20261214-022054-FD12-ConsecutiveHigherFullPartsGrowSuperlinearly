# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős–Graham question on superlinear growth of consecutive higher full parts

## Original statement

    For every fixed pair of integers $r\ge 3$ and $k\ge 2$, does there exist a real $\varepsilon=\varepsilon(r,k)>0$ such that $\limsup_{n\to\infty}G_r(n,k)/n^{1+\varepsilon}=+\infty$?

## Source or original work

    Paul Erdős and Ronald L. Graham, Old and New Problems and Results in Combinatorial Number Theory, Monographies de L’Enseignement Mathématique 28, 1980. Section 8, Diophantine Problems, printed page 69. The displayed upper limit and the following sentence discussing the third-order case.

## Definitions and assumptions

    For a positive integer $m=\prod_p p^{v_p(m)}$ and an integer $r\ge 2$, its $r$-full part is $B_r(m)=\prod_{p:\,v_p(m)\ge r}p^{v_p(m)}$. Each factor includes the full exponent of the prime in $m$. Write $G_r(n,k)=\prod_{i=1}^{k}B_r(n+i)$ for positive integers $n,k$. An empty product is $1$.

## Source attribution

Authors: Paul Erdős, Ronald L. Graham

Location: Section 8, Diophantine Problems, printed page 69. The displayed upper limit and the following sentence discussing the third-order case.

Wouter van Doorn pointed out the existential reading of the exponent gain. A complete elementary construction and a fixed Lean proof give a positive gain for each pair. S. D. Hughes reports a larger range of gains.

Previous manuscript commit: `1b6f12054d791ac13bb491762afaf16e1b4e3bb3`

## 中文题名

埃尔德什与格雷厄姆关于连续整数高阶强幂部分乘积的超线性增长问题

## 中文题面

对每组固定的整数 $r\ge 3$ 和 $k\ge 2$，是否存在实数 $\varepsilon=\varepsilon(r,k)>0$，使 $\limsup_{n\to\infty}G_r(n,k)/n^{1+\varepsilon}=+\infty$？

## 中文假设

设正整数 $m$ 的素因数分解为 $m=\prod_p p^{v_p(m)}$。对整数 $r\ge 2$，$m$ 的 $r$ 阶强幂部分为 $B_r(m)=\prod_{p:\,v_p(m)\ge r}p^{v_p(m)}$，每个保留的素因数取它在 $m$ 中的完整指数。对正整数 $n,k$，记 $G_r(n,k)=\prod_{i=1}^{k}B_r(n+i)$。空积为 $1$。

## 中文来源说明

保罗·埃尔德什、罗纳德·格雷厄姆，《组合数论的新老问题与结果》，L’Enseignement Mathématique 专著第 28 卷，1980 年。 第八节「丢番图问题」，印刷第 69 页。高阶强幂部分的上极限公式及后面的三阶说明。
