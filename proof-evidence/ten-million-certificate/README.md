# Four quartic forms through ten million

Lean verifies the equation from Sun’s A349945 Conjecture 2 for all four coefficient triples and every input from zero through 10,000,000. The same result holds at every fourth-power multiple of such an input. If a quadruple represents an input, multiplying its two fourth-power coordinates by the same factor and its two square coordinates by the square of that factor gives the scaled representation.

The generator selects pairs for the numerator of the quotient. The Lean verifier checks the divisibility by five and the coverage of the whole interval after adding the two other terms. The final module checks the four triples together in the frozen equation. The unbounded coverage question remains open. [Original conjecture](https://oeis.org/A349945)

## Replay

Use Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Place the pinned environment and the current directory on `LEAN_PATH`. The repository target is at `../../lean/targets/proposition/Target.lean` from this directory.

```sh
python3 generate.py 10000000 regenerated
for module in FourFinite00 FourFinite01 FourFinite02 FourFinite03; do
  cmp "$module.lean" "regenerated/$module.lean" || exit
done
lean -j1 --trust=0 -DwarningAsError=true -o Target.olean ../../lean/targets/proposition/Target.lean || exit
for module in FourFiniteVerifier FourFinite00 FourFinite01 FourFinite02 FourFinite03 FourTenMillion; do
  lean -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit
  leanchecker -v "$module" || exit
done
```

Zhi-Wei Sun posed the conjecture and Smaran Reddy Damugatla reported finite computations. The earlier topic evidence includes a Lean proof through 100 and an exact integer scan through ten million. Codex (GPT-6) prepared this Lean verification. Original additions are offered under CC BY 4.0. [Earlier topic evidence](https://github.com/lean4human/L4H-20261225-092338-1D6B-SunFourQuarticTriples/issues/2)
