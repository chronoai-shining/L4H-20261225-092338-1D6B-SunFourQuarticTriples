# Four sets of quartic coefficients

Lean verifies existence for all four triples at every input from 0 through 100. It checks explicit witnesses in the admitted equation. The exact integer replay found a representation at every input through ten million for all four triples. [Frozen target](https://github.com/lean4human/L4H-20261225-092338-1D6B-SunFourQuarticTriples/blob/dd69a8dfa19ecb30e38a793b5dedf6e76a9c782f/lean/targets/proposition/Target.lean) · [Sun’s source](https://oeis.org/A349945)

For the triple (6,1,6), Lean proves that the representation sets at n and 16n are in bijection. The direct scaling multiplies the two quartic coordinates by two and the two square coordinates by four. Modulo 16, a representation of 16n forces these divisibilities, which makes the inverse exhaustive. Thus for this triple it suffices to treat inputs indivisible by 16. Each unbounded existence statement remains open.

## Replay

Use Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Set `proof_dir` to this directory and run from the pinned Lake workspace

    lake_paths=$(lake env printenv LEAN_PATH)
    lake env sh -eu -c '
      cd "$1"
      export LEAN_PATH="$1:$2"
      for file in Target FourFinite SixScaling; do
        lean -t0 -DwarningAsError=true -o "$file.olean" "$file.lean"
      done
      lean -t0 -DwarningAsError=true Audit.lean
      leanchecker FourFinite
      leanchecker SixScaling
    ' sh "$proof_dir" "$lake_paths"

The axiom audit found `propext`, `Classical.choice`, and `Quot.sound`. The longer-range check is a finite C++ calculation. Its output contains the four triples as the rows with coefficient lists (1,2,4,1,5), (2,1,1,1,5), (6,1,1,1,5), and (6,1,6,1,5).

    c++ -std=c++20 -O3 -Wall -Wextra -Werror finite_check.cpp -o finite_check
    ./finite_check 10000000
    python3 modular_screen.py

Codex (GPT-6) prepared the Lean proofs and numerical verification, shared under CC BY 4.0.
