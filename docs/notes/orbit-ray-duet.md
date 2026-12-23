# Double use of the secant construction

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Use `SeamData` from `orbit-ray-seam.md`. Here p and q are prime, q≥17, t=p+1, B=q^b, K=2^(a+1), g=B−t≥0, X=qt−K>0, 10B≤11t and p≥129(X+8q)+257.

## An exact formula on a larger range

For every such q we now have

    X ≤ (q−1)g + 2 floor(g/(q−1))
        implies L(2qp) = p² K q^(b+2).

Each of the two gains relative to `orbit-ray-loom.md` is useful. Reflection doubles the extra saving per group, and an independent assignment of leftover slots retains the whole term (q−1)g for any residue class. For each q and every N≥1 some single pair K,B supports N primes p>N satisfying all hypotheses with

    (q−1)g + floor(g/(q−1)) + N < X ≤ (q−1)g + 2 floor(g/(q−1)).

Any `Loom.Scheme` of size h≥1 replaces the 2 in the formula by 2(h−1). In particular when q=17 the earlier four-point scheme yields

    X ≤ 16g + 6 floor(g/16)
        implies L(34p) = p² K 17^(b+2).

Again there are N primes p>N for some single K,B obeying this stronger test and 16X>259g simultaneously. These statements concern the period for all positive heights. The necessity inequality from `orbit-ray-seam.md` leaves an unresolved interval above these ranges.

## The construction

A q slot records the first b q-adic digits of the height in the q by q^(b+1) projection. A prefix records b−1 digits, so it contains q slots indexed by a digit in F_q. A binary height belongs to Z/K. Each label has one point for each binary side x and each column u in F_q. A triple using at most two labels must avoid a line in at least one of the two projections.

One group has two disjoint prefixes e₀,e₁, two main labels i₀,i₁, two other labels j₀,j₁, and q−3 further labels indexed by d outside {0,1,−1}. The scheme gives a set H of h active columns, a point (u,f(u)) above each active column and a 2-coloring of parabola points. Use a different even height Aₓ for each x, reserving both Aₓ and Aₓ+K/2.

- Label iₓ stays in eₓ. Its digit is 0 and final digit u² except at columns in H on side x, where the digits are 1 and f(u). At active columns it uses Aₓ on both sides. Each other column uses a private odd height shared across sides.
- Label jₓ uses digit 1 in eₓ on side 1−x. Its binary height is one of Aₓ and Aₓ+K/2 selected by the parabola coloring. On side x it uses digit −1 in e₁₋ₓ with binary height Aₓ+K/2.
- A further label d uses digit d in e₁₋ₓ on side x and one private even binary height. Every non-main label has final digit u².

The two orientations share all q−1 labels other than the main labels. Their q-adic images stay disjoint where required. For triples with a repeated main label or repeated jₓ, project to the old one-orientation proof for that x. In this view j₁₋ₓ supplies the digit −1, and its varying binary heights maintain the parity constraints. Triples repeating any further label use the separate argument in `DuetFixed`.

One group therefore uses q+1 labels, 2q slots and 2(q−h)+4+(q−3)=3q+1−2h binary heights. With c=floor(g/(q−1)), s=g−(q−1)c and r=t−g−2c take c groups, r ordinary labels consuming one slot and q binary heights each, and s ordinary labels consuming two slots and one binary height each. Then

    t = r+s+(q+1)c
    B = r+2s+2qc
    qr + s + (3q+1−2h)c = qt − (q−1)g − 2(h−1)c.

The assumptions imply r≥0 and the auxiliary reserve 8qc≤K/2 used for the parity assignment. This gives a witness for `SeamData.selection`, which transfers it to the full least period.

## Lean verification

The 20 new files have prefix `TorusFiveArborOrbitRayDuet`, namespace `Torus.Duplex.Doubled`. See `DuetAssembly` for `volume`, `DuetExact` for `enough`, `succeeds`, `four`, `least`, and `DuetMany` and `DuetStronger` for the two infinite family statements `many` and `many_four`. The latter combine the tilted powers and short-prime lemmas from Seam with centers strictly inside the new intervals. For all q the first center is B−8(q−1)z with z=floor((qB−K)/(8(q−1)(2q−1)+12)). At q=17 the second is B−floor(4(17B−K)/133).

Each file passed a targeted Lean check with warnings as errors. The 72 named theorem checks in `TorusFiveArborOrbitRayDuetCheck.lean` reported only standard Lean axioms, recorded in `orbit-ray-duet-axioms.txt`.
