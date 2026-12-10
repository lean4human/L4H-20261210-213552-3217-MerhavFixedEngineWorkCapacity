# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can a single fixed information engine attain work capacity on every tape?

## Original statement

    For some finite alphabet $A$ with at least two symbols, does there exist a positive resource pair $(m,s)$ and one engine $E\in\mathcal E(m,s)$ such that, for every deterministic one-sided input tape $x\in A^{\mathbb N}$,
    $$
    \liminf_{J\to\infty}w_J(E,x)=C(x)?
    $$
    The same engine, including its joint initial memory law, is chosen before the input tape and its prefix length.

## Source or original work

    Neri Merhav. Universal Work Extraction from Individual Sequences by Finite–State Information Engines. arXiv:2611.33984v1, 25 November 2026. Section 9, “Open problems,” final question, printed p. 23. Section 3, Definition 1, Eq. (3.3), defines work capacity.

## Definitions and assumptions

    Let $kT>0$. An engine in $\mathcal E(m,s)$ is a finite ordered cascade. Stage $r$ acts on $A^m\times S_r$, where each memory set $S_r$ is finite and nonempty and $\prod_r |S_r|\le s$. Each stage has a fixed real energy function $E_r$, a finite continuous-time Markov generator $Q_r$ reversible for the Gibbs weights proportional to $\exp(-E_r/(kT))$, and a fixed finite interaction time $\tau_r$. Its transition kernel is $\exp(\tau_r Q_r)$. A stage retains the other stages’ memories and passes its output block to the next stage. Loading the next aligned input block costs zero work. A transition from $z$ to $z'$ at stage $r$ extracts $E_r(z')-E_r(z)$.
    
    For $J\ge 1$, let $W_{mJ}(E,x)$ be the total extracted work on the first $J$ aligned blocks, and let $w_J(E,x)=\mathbb E_E[W_{mJ}(E,x)]/(mJkT)$. The expectation uses the engine’s transition laws and its joint initial memory law, which may correlate the stages. Definition 1 sets
    $$
    C_{m,s}(x)=\liminf_{J\to\infty}\sup_{F\in\mathcal E(m,s)}w_J(F,x),
    \qquad
    C(x)=\sup_{m,s\ge 1} C_{m,s}(x).
    $$
    The competitor $F$ in the inner supremum can depend on both $x$ and $J$.
