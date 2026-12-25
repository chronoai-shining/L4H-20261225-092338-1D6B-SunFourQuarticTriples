import argparse
from math import isqrt
from pathlib import Path

TRIPLES = ((1, 2, 4), (2, 1, 1), (6, 1, 1), (6, 1, 6))


def rows_for(a, b, c, limit):
    n_x = isqrt(isqrt(limit // a)) + 1
    n_y = isqrt(limit // b) + 1
    squares = sum(1 << (b * y * y) for y in range(n_y))
    missing = (1 << (limit + 1)) - 1
    left = 0
    for x in range(n_x):
        left |= squares << (a * x**4)
    left &= missing

    candidates = {}
    for z in range(isqrt(isqrt(5 * limit // c)) + 1):
        quartic = c * z**4
        max_w = isqrt(5 * limit - quartic)
        for residue in range(5):
            if (quartic + residue**2) % 5:
                continue
            for w in range(residue, max_w + 1, 5):
                candidates.setdefault((quartic + w**2) // 5, (z, w))
    rows = []
    for value, pair in sorted(candidates.items()):
        newly_covered = missing & (left << value)
        if newly_covered:
            rows.append(pair)
            missing ^= newly_covered
            if not missing:
                return n_x, n_y, rows
    least_gap = (missing & -missing).bit_length() - 1
    raise ValueError(f"no representation found for {least_gap} with {(a, b, c)}")


def make_lean_module(index, triple, limit):
    a, b, c = triple
    n_x, n_y, rows = rows_for(a, b, c, limit)
    sections = ["import FourFiniteVerifier", "", "set_option maxRecDepth 4096", "", "namespace SunFourFinite", ""]
    groups = {}
    for z, w in rows:
        q = (c*z**4+w*w)//5
        groups.setdefault(q//8192, []).append((z,w))
    pair_names = []
    for block, pairs in sorted(groups.items()):
        for start in range(0, len(pairs), 80):
            name = f"block_{index}_{block}_{start}"
            pair_names.append(name)
            items = ", ".join(f"({z}, {w})" for z, w in pairs[start:start+80])
            sections.append(f"private def {name} : ℕ × List (ℕ × ℕ) := ({block}, [{items}])")
    sections.append("")
    chunk_names = []
    for start in range(0, len(pair_names), 80):
        chunk = f"blocks_{index}_{start}"
        chunk_names.append(chunk)
        sections.append(f"private def {chunk} : List (ℕ × List (ℕ × ℕ)) :=")
        data = pair_names[start:start+80]
        sections.append("  [" + ",\n   ".join(data) + "]")
        sections.append("")
    joined = " ++ ".join(chunk_names)
    sections.extend([
        f"theorem case{index} : ∀ n ≤ {limit}, Represents {a} {b} {c} n := by",
        "  intro n hn",
        f"  exact certify {a} {b} {c} {n_x} {n_y} {limit + 1}",
        f"    ({joined}) (by decide +kernel) n (by omega)",
        "",
        "end SunFourFinite",
        "",
    ])
    print(f"{index:02} {triple} certified inputs 0..{limit}, retained pairs {len(rows)}", flush=True)
    return "\n".join(sections)


def main():
    parser = argparse.ArgumentParser(description="Generate candidate witnesses for the Lean verifier.")
    parser.add_argument("limit", type=int)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    if args.limit < 0:
        parser.error("limit must be nonnegative")
    args.directory.mkdir(parents=True, exist_ok=True)
    for index, triple in enumerate(TRIPLES):
        path = args.directory / f"FourFinite{index:02}.lean"
        path.write_text(make_lean_module(index, triple, args.limit), encoding="utf-8")


if __name__ == "__main__":
    main()
