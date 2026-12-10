# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Štampach–Waclawek’s conjecture on positive series coefficients for the original Birman weight (Remark 2.14)

## Original statement

    Let $\ell$ be a positive integer and $p>1$ a real number. Let $\Gamma$ be the Euler Gamma function, set $a=1-1/p$ and $C=\prod_{j=0}^{\ell-1}(a+j)$, and define the original Birman weight for integers $n\ge\ell$ by
    
    $$
    \rho_n^{(\ell,p)}
    =
    \left[C\frac{\Gamma(n-\ell+1)}{\Gamma(n+a)}\right]^{p-1}
    \sum_{j=0}^{\ell}(-1)^j\binom{\ell}{j}
    \left[\frac{\Gamma(n-\ell+j+a)}{\Gamma(n-\ell+j+1)}\right]^{p-1}.
    $$
    
    For every such pair $(\ell,p)$, does there exist a single sequence of real coefficients $(A_k^{(\ell,p)})_{k\ge1}$ with $A_k^{(\ell,p)}>0$ for every $k\ge1$, such that for every integer $n\ge\ell$ the series below converges and the equality holds?
    
    $$
    \rho_n^{(\ell,p)}
    =
    \frac{C^p}{n^{\ell p}}
    \left(1+\sum_{k=1}^{\infty}\frac{A_k^{(\ell,p)}}{n^k}\right).
    $$

## Source or original work

    František Štampach and Jakub Waclawek, Optimal discrete $p$-Hardy–Rellich–Birman inequalities, arXiv:2605.25238v1 (2026). Remark 2.14, equation (2.15), p. 8. Theorem 2.11 defines the weight in equation (2.11), p. 8, from the parameter sequence in equation (2.10), p. 7.

## Definitions and assumptions

    $\ell$ is a positive integer and $p>1$ is real. The expansion is evaluated at integer indices $n\ge\ell$.
