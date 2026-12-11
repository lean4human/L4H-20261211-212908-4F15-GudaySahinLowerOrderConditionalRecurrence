# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lower-order recurrences for general conditional sequences with period greater than three

## Original statement

    Let $m$ and $r$ be positive integers with $r>3$. Consider real sequences $(q_n)_{n\ge 0}$ defined by Equation (1).
    
    $$
    q_n=\sum_{j=1}^{m} a_{n\bmod r,j}\,q_{n-j}\qquad(n\ge m).
    $$
    
    Let $k=\lceil m/r\rceil$ be the least positive integer with $m\le kr$. Equation (2) has order $kr^2$, the largest lag in the displayed recurrence. For each of the ranges $m<r$ and $m>r$, find a constant-coefficient linear recurrence for these sequences whose order is strictly smaller than $kr^2$. In forward form the requested relation is
    
    $$
    q_{n+d}=\sum_{j=0}^{d-1} b_j\,q_{n+j}\qquad(n\ge 0),
    \qquad 1\le d<kr^2.
    $$

## Source or original work

    Emre Güday and Murat Sahin, Linear Recurrence Relations Satisfied by the General Conditional Sequences, Integers 26, article A5 (2026). Open Problem Two on page sixteen. Equations One and Two on page two give the input recurrence and the comparison order.

## Definitions and assumptions

    The coefficient table has arbitrary real entries $a_{i,j}$ for $0\le i<r$ and $1\le j\le m$. The initial values $q_0,\ldots,q_{m-1}$ are arbitrary real numbers. The recurrence fixes the later terms. The order $d$ and coefficients $b_0,\ldots,b_{d-1}$ may depend on the table and must work for every choice of initial values. The first $d$ terms of the constant-coefficient recurrence are inherited from $(q_n)$.
