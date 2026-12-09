# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    García Fernández–Paletta–Retore Conjecture 3a on minimum circuit depth for a three-inhomogeneity chain of length 3m

## Original statement

    Let $m$ and $r$ be integers with $m\ge 1$ and $1\le r\le m$. In an open chain of $N=3m$ sites, fix the numbers of $-\kappa$ and $\rho$ inhomogeneities at $m$ and $r$, respectively. The remaining sites carry $+\kappa$. Prove that the minimum depth of the circuit for $t(\kappa)$ is four, and that equation (75) attains it with the placements
    $$
    \{3j+2:0\le j<m\}\quad\text{for }-\kappa,\qquad
    \{3j+1:0\le j<r\}\quad\text{for }\rho.
    $$

## Source or original work

    Miguel García Fernández, Chiara Paletta, and Ana L. Retore. Open-boundary integrable quantum circuits with different geometries. arXiv:2607.02093v1, 2 July 2026. §3.3.1, printed and PDF p. 25, Conjecture 3a and equation (75). The order of the gates is given by Lemmas 1 and 2, equations (40) and (51).

## Definitions and assumptions

    Number the sites from $1$ to $N$. The two position sets are disjoint and site $N$ cannot carry $\rho$. The minimum is over all placements with the specified counts. Use the local gates in the $t(\kappa)$ construction of Lemmas 1 and 2, after removing scalar identity factors from regularity.
    
    In application order, the first pass goes through bonds $(j,j+1)$ in decreasing $j$, using $U$ on $+\kappa$ bonds and $W$ on $\rho$ bonds. Then apply the right boundary gate on site $1$. The second pass goes through the bonds in increasing $j$, using $U$ on $-\kappa$ bonds and $V$ on $\rho$ bonds. The label of a bond is the inhomogeneity at its site $j$. The left boundary gate on site $N$ acts at the start if site $N$ carries $+\kappa$, and at the end if it carries $-\kappa$. A $D$-layer schedule assigns each gate occurrence to one of $D$ layers and preserves the relative order of gates that share a site. Depth is the least possible $D$ for this list of local gates.
