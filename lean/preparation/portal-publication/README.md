# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Multiple symmetry orbits of even-dimensional face-magic hypercubes

## Original statement

    Fix a ring $R$, a nonnegative integer $m$, and a subset $E\subseteq R$ with $|E|=2^n$, where $n=2m$. Which such sets $E$ admit more than one $W(B_n)$-orbit of face-magic hypercubes with entry set $E$?
    
    Write $[n]=\{1,\ldots,n\}$ and label its subsets bijectively by $E$. A labeling $f$ is face-magic if there is a common sum $C\in R$ such that
    $$f(S)+f(S\cup\{i\})+f(S\cup\{j\})+f(S\cup\{i,j\})=C$$
    for every $S\subseteq[n]$ and all distinct $i,j\in[n]\setminus S$. The action of $W(B_n)$ reindexes the vertices by permutations of the coordinates and independent coordinate flips. In subset notation a reindexing has the form $S\mapsto \sigma(S)\mathbin{\triangle} U$ for a permutation $\sigma$ of $[n]$ and a subset $U\subseteq[n]$, where $\triangle$ denotes symmetric difference.
    
    Prove the following criterion in terms of the entries. Choose any $a\in E$. For $m>0$, take $B\subseteq E\setminus\{a\}$ with $|B|=n$ and take a candidate sum $C=a+x+y+z$ with distinct $x,y\in B$ and $z\in E\setminus(\{a\}\cup B)$. Retain the pair $(B,C)$ exactly when
    $$\left\{(-1)^{|T|}\left((1-|T|)a-\sum_{t\in T}t+\left\lfloor |T|/2\right\rfloor C\right): T\subseteq B\right\}=E.$$
    The entries admit more than one orbit if and only if $m>0$ and at least two distinct pairs are retained. In dimension zero the single vertex has a unique labeling.
    
    The paper's parenthesis also mentions most-perfect hypercubes. Its completeness condition imposes the same sum on all antipodal pairs. For example, over the integers the entry set $\{1,2,3,4\}$ in dimension two gives three ordinary face-magic orbits, of which one satisfies that condition.

## Source or original work

    Manjul Bhargava. The existence and uniqueness of magic-faced hypercubes, and applications to Khajuraho most-perfect magic squares, cubes, and hypercubes. First arXiv version, 2026. Section Six, subsection Two, opening question of the second item on printed page twenty-nine.

## Definitions and assumptions

    The ring is unital, may be noncommutative, and may have any characteristic. The prescribed entries are distinct. Dimension zero is included.
