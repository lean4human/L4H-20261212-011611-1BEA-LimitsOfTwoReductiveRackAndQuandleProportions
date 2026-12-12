# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Limiting proportions of two-reductive racks and quandles

## Original statement

    For each positive integer $n$, let $r(n)$ and $q(n)$ count the isomorphism classes of racks and quandles of order $n$, respectively. Let $r_{\mathrm{2\text{-}red}}(n)$ and $q_{\mathrm{2\text{-}red}}(n)$ count the two-reductive classes in the respective families.
    
    As the order runs through all positive integers, determine the following limits, if they exist.
    
    $$\lim_{n\to\infty}\frac{r_{\mathrm{2\text{-}red}}(n)}{r(n)}\qquad\text{and}\qquad\lim_{n\to\infty}\frac{q_{\mathrm{2\text{-}red}}(n)}{q(n)}.$$
    
    For each ratio, give its exact limit value and prove convergence, or prove that it has no real limit.

## Source or original work

    Petr Vojtěchovský and Seung Yeop Yang, Enumeration of racks and quandles up to isomorphism, preprint of November 12, 2019. Problem Six dot Two in Section Six on page fourteen.

## Definitions and assumptions

    A rack is a nonempty set $X$ with a binary operation $*$ for which every left translation $y\mapsto x*y$ is bijective and $x*(y*z)=(x*y)*(x*z)$ holds for all $x,y,z\in X$. A quandle is a rack satisfying $x*x=x$ for every $x\in X$. A rack or quandle is two-reductive if $(x*u)*v=(y*u)*v$ for all $x,y,u,v\in X$. Isomorphisms are bijections preserving the operation. The operation $x*y=y$ is a quandle on each nonempty carrier, so both denominators are positive.
