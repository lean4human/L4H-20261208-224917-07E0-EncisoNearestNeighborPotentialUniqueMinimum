# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Unique minimum of the nearest-neighbor spin-chain potential

## Original statement

    For every integer $N\ge 2$, is the site configuration $\xi$ the unique global minimizer of $U$ in the increasing chamber $C$? Equivalently, does there exist a solution $\xi$ in $C$ of equation (6) such that every $x\in C$ satisfies $U(\xi)\le U(x)$, with $U(x)=U(\xi)$ implying $x=\xi$?

## Source or original work

    A. Enciso, F. Finkel, A. González-López, and M. A. Rodríguez, A novel quasi-exactly solvable spin chain with nearest-neighbors interactions, arXiv:0704.3046v1 (23 April 2007), journal DOI 10.1016/j.nuclphysb.2007.07.001. §3, printed and PDF p. 13, first limitation of the standard freezing trick in the paragraph after equations (31)–(32). The chamber and site equations are given in (10) and (6), and the potential is given in (31).

## Definitions and assumptions

    For $N\ge 2$, set $C=\{x\in\mathbb R^N:x_1<\cdots<x_N\}$. Use cyclic indices, so that $x_0=x_N$ and $x_{N+1}=x_1$, and use the same convention for $\xi$. The chain sites satisfy equation (6).
    
    $$
    \xi_i=\frac{1}{\xi_i-\xi_{i-1}}+\frac{1}{\xi_i-\xi_{i+1}},
    \qquad 1\le i\le N.
    $$
    
    The scalar potential is defined by equation (31).
    
    $$
    U(x)=\sum_{i=1}^N x_i^2+\sum_{i=1}^N\frac{2}{(x_i-x_{i+1})^2}
    +\sum_{i=1}^N\frac{2}{(x_i-x_{i-1})(x_i-x_{i+1})}.
    $$
