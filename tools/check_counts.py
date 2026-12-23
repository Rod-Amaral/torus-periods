"""Cross-check the binary counting example in docs/counting-precedents.md.

A direct enumeration of the circular identity / circular bit-flip example of
Baumeler, Feix and Wolf (2014, Figure 3). This does not check torus geometry.
"""
from itertools import product


def main():
    bits = (0, 1)
    outputs = list(product(bits, repeat=3))
    functions = list(product(bits, repeat=2))
    hits = []
    for rules in product(functions, repeat=3):
        selected = []
        for j, x in enumerate(outputs):
            for t in bits:
                if all(rules[i][x[i - 1] ^ t] == x[i] for i in range(3)):
                    selected.append((j, t))
        if len(selected) != 2:
            raise SystemExit(f"Wrong count at {rules}: {selected}")
        hits.append(selected)

    # Constant functions require one choice per output. Try every such choice.
    tested = 0
    for choice in product(bits, repeat=len(outputs)):
        tested += 1
        if all(sum(choice[j] == t for j, t in pair) == 1 for pair in hits):
            raise SystemExit(f"Unexpected sheet {choice}")
    print(f"All {len(hits)} tests hit twice. None of {tested} selections is a sheet.")


if __name__ == "__main__":
    main()
