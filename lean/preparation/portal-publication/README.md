# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum-weight independence of Hou–Zhao sum-free codes

## Original statement

    Let $K=\mathbb F_q$ be a finite field, $n\ge 2$, and $1\le s\le n-1$. A map $h\colon K^n\to K^n$ is $s$th-order sum-free if $\sum_{x\in A}h(x)\ne 0$ for every $s$-dimensional affine $K$-subspace $A$ of $K^n$.
    
    For such a map $h$, let $C_s(h)$ be the $K$-linear code with the parity-check matrix in (4.7). Its columns run over all $x\in K^n$. Its rows are the evaluation vectors of a generating set of the Reed–Muller code $R_q(s(q-1)-1,n)$ and the evaluation vectors of all $n$ coordinate functions of $h$. Here $R_q(r,n)$ is the space of evaluations of reduced polynomials of total degree at most $r$, with each variable's exponent less than $q$.
    
    Let $d(C)$ be the minimum Hamming weight among the nonzero words of a code $C$, where the Hamming weight is the number of nonzero coordinates. For every such $K,n,s$ and every two $s$th-order sum-free maps $f,g\colon K^n\to K^n$, is $d(C_s(f))=d(C_s(g))$?

## Source or original work

    Hou and Zhao, arXiv:2609.31489v1, §4.2, printed p. 14, the paragraph immediately after Theorem 4.6. This registers the minimum-weight part of the independence question.

## Definitions and assumptions

    The same finite field $K$ and the same parameters $n\ge 2$ and $1\le s\le n-1$ are used for both maps. Both maps are defined on the entire $K^n$ and satisfy the sum condition on every affine $s$-plane.
