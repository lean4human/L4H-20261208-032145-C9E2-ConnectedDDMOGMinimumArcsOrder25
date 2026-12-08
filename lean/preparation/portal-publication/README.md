# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum arc count of a connected difference distance magic oriented graph on 25 vertices

## Original statement

    Determine the minimum number of arcs in a connected difference distance magic oriented graph (DDMOG) on exactly 25 vertices and compare it with $MS(25)$, the minimum among all DDMOGs of order 25 with no isolated vertices. Prove that a connected example with 38 arcs exists and that every connected example has at least 38 arcs. Thus the connected minimum equals the value $MS(25)=38$ from Theorem 1.14 and Table 2.

## Source or original work

    Aceska–Lort–Ripperger–Wilcher, Question 1.15 at order 25, arXiv:2611.10196v1. Definitions 1.1–1.2 give the weights and the labeling, and Definition 1.13 defines MS. Theorem 1.14 and Table 2 give the no-isolated-vertex minimum 38. The connected attainment at order 25 was established in TrureTuring.

## Definitions and assumptions

    The graph is an orientation of a finite simple graph, so there are no loops, parallel arcs or opposite arc pairs. Connectedness refers to the underlying undirected graph, and an isolated vertex has no incident arc. A DDM labeling is a bijection $f:V	o{1,ldots,25}$ for which all vertex weights are the same integer. The weight at $v$ is $sum_{u	o v} f(u)-sum_{v	o u}f(u)$.
