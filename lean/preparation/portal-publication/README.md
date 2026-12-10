# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the Intrinsic Dimension of a Deep Linear Network’s Solution Set Its Input Dimension?

## Original statement

    Let $L\ge 1$ be an integer and let $M_0=D,M_1,\ldots,M_L$ be positive integers. For any nonzero $u_\star\in\mathbb{R}^D$, consider the bias-free, scalar-output network $x\mapsto a^\top W_L\cdots W_1x$ and its solution set
    $$
    \Theta=\{(W_1,\ldots,W_L,a)\in\mathbb{R}^p:W_1^\top\cdots W_L^\top a=u_\star\},
    \qquad p=\sum_{\ell=1}^L M_\ell M_{\ell-1}+M_L,
    $$
    where $W_\ell\in\mathbb{R}^{M_\ell\times M_{\ell-1}}$ and $a\in\mathbb{R}^{M_L}$. Identify the parameters with $\mathbb{R}^p$ by their entries.
    
    For each integer $0\le d<p$, draw $g,v_1,\ldots,v_d$ independently from $\mathcal{N}(0,I_p)$ and set $V_d=g+\operatorname{span}_{\mathbb{R}}\{v_1,\ldots,v_d\}$. Thus $V_0=\{g\}$. Set $V_p=\mathbb{R}^p$. As in the paper, define
    $$
    d_{\mathrm{int}}(\Theta)=\inf\{d\in\{0,\ldots,p\}:\Pr[V_d\cap\Theta\ne\varnothing]=1\},
    $$
    with $\inf\varnothing=+\infty$.
    
    Is $d_{\mathrm{int}}(\Theta)=D$ for every such depth, architecture, and nonzero target?

## Source or original work

    Ernesto Araya, Gitta Kutyniok, Weilin Li, Johannes Maly, and Manjot Singh, Formalizing the Intrinsic Dimension of Objective Landscapes by a Generalized Notion of Co-dimension, arXiv:2610.39674v1 (29 October 2026). DOI 10.48550/arXiv.2610.39674. §4.1, p. 23, paragraph after Proposition 19 beginning “There are two interesting insights”. Definitions 1–2 and equation (3) on p. 5 specify the random plane and threshold. Equation (20) and Theorem 17 on p. 22 specify the solution set.

## Definitions and assumptions

    The depth and all widths are positive integers. The target $u_\star$ is nonzero, and the network output is scalar. The random affine plane follows Definition 1 of the paper, using the equivalent Gaussian column-span construction.
