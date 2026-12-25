# Four choices of coefficients for fourth powers and squares with denominator five

## Original statement

For each $(a,b,c)\in\{(1,2,4),(2,1,1),(6,1,1),(6,1,6)\}$ and every nonnegative integer $n$, are there nonnegative integers $x,y,z,w$ such that
$$n=ax^4+by^2+\frac{cz^4+w^2}{5}\,?$$

## Source or original work

Zhi-Wei Sun posed the second conjecture. Smaran Reddy Damugatla reports computational checks for all four choices.

## Definitions and assumptions

The quotient must be exact. Each displayed choice of coefficients is fixed before $n$ is given. The four unknowns may depend on that choice and on $n$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Sun on fourth powers and squares with eight choices of coefficients

https://raw.githubusercontent.com/oeis/oeisdata/1e1949b90910bdfb004d00629912506087e5a27a/seq/A349/A349945.seq

Paper 6b2d9a0fa3bf4a321ae90902 / 5 / root

SHA-256: 384478bd168926d9a833eb78ca683ab83e657e1ecd972c2504263f66e59cb9cc

Zhi-Wei Sun, OEIS A349945, revision thirty-five, line eight, Conjecture two for the four ordered triples.

%C A349945 Conjecture 2: Each n = 0,1,2,... can be written as a*x^4 + b*y^2 + (c*z^4 + w^2)/5 with x,y,z,w nonnegative integers, provided that (a,b,c) is among the four triples (1,2,4), (2,1,1), (6,1,1), (6,1,6).
