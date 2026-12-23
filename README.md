# The limiting difference in Cestnik’s continuous model

## Original statement

Let $f(x)=2^{1/4}\sqrt{x}$ for $x\ge0$. The continuous model has the limiting difference
$$\lim_{x\to+\infty}\left[f(x+1)-f\bigl(x-f(f(x))^2\bigr)\right]=1.$$

## Source or original work

Rok Cestnik gives this continuous approximation in A399998 as motivation for the discrete conjecture. The entry reports the balance without a written proof.

## Definitions and assumptions

The variable is real and tends to positive infinity. All square roots are nonnegative. The expression only needs to be evaluated for sufficiently large inputs.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Square root growth in Cestnik’s nested recurrence

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A399/A399998.seq

Paper 6b2b91a4ca2843b0b399647c / 5 / root

SHA-256: 7ba8da6c6715b5c69c8b3e56c18d5f6591f3fb4296f3c398de828ca8c84d03e1

Rok Cestnik, OEIS A399998, revision six, line seven, continuous model in the second sentence.

The sequence appears to grow proportionally to sqrt(n). This is also suggested by the continuum approximation f(x+1) - f(x - f(f(x))^2) ~ 1, for which f(x) = 2^(1/4)*sqrt(x) gives an asymptotic balance.
