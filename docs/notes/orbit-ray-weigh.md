# A weighted count of binary heights at width 2qp

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Exact periods from the upper obstruction

Let p,q be prime with q≥17 and p≥12q+4. Put t=p+1, B=q^b where b=clog_q(t), g=B−t, and 2K the least power of 2 at least qt. The following theorem applies without any relative size restriction on qt−K.

    K + (q+1)g < qt    implies    L(2qp) = 2K p² q^(b+2).

Both the least period and its divisibility into every period are verified. Two explicit instances passing this test while the earlier inequality in `orbit-ray-seam.md` does not exclude K are

| Width | q | p | K | B | Least period |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 46,562 | 31 | 751 | 16,384 | 961 | 17,067,762,238,128,128 |
| 117,742 | 17 | 3,463 | 32,768 | 4,913 | 1,115,910,902,332,325,888 |

For every q≥17 as above, and every N≥1, there is one pair K,B with at least N primes p>N satisfying `SeamData` and

    (q+1)g + N < qt−K < (q−1)(g+4 floor(g/(q−2))) − N.

Hence the improvement on the earlier inequality is unbounded on actual primes for each fixed q. The infinite family uses the center B−floor((qB−K)/(2q+2)) within tilted windows of powers.

## A coupled bound on period exponents

Under the initial assumptions define A as the first power of 2 at least t and T=max(0,qt−(q+1)g). Then the exponent of 2 in L is at least clog₂(T). If T>A the stronger joint conclusion is

    p² 2^clog₂(T) q^(b+2) divides L(2qp).

In particular the exponent of q is then exactly b+2 by the earlier upper bound. In general the exponent is clog_q(2t)+1 except possibly when B<2t and T≤A, which imply

    0 < q(2t−B) < 3t.

This reduces 5t to 3t in the exceptional window from `orbit-ray-relief.md`.

## A shorter transition interval

Under `SeamData` write K=2^(a+1). The threshold r for t=p+1 from `orbit-ray-seam.md` can now be taken in [C,D], with

    C = floor((K+(q−1)B)/(2q−1)),
    D = floor((K+(q+1)B)/(2q+1)).
    (2q−1)(2q+1) max(D−C−1,0) < 2(qB−K).

This roughly halves the old bound on interval length. Equal values of floor(C/2) and floor(D/2) settle the entire interval, since p is odd. The lower test in `orbit-ray-duet.md` improves the C side further for a range of t.

## The local inequality

Given a board of t labels with binary height U=2^a and q-height qB, consider a prefix P of the first b−1 q-adic digits, with b≥1. For each binary side x count the rows whose column zero has prefix P. Call these counts X,Y on the two sides. There are at most q rows per side. Assign P the following binary heights on each side.

- Values that occur at column zero in its rows.
- Values all of whose occurrences on the given side belong to these rows.

Only values that occur are counted. The sets are disjoint between prefixes on each side by column-zero injectivity. Write V,W for their sizes on the two sides. The key inequality is

    (2q+1)(X+Y) ≤ V+W + 2(q+1)q.

Summation gives (2q+1)t≤U+(q+1)B, or qt≤U+(q+1)(B−t). If X+Y≤q+1 then V+W≥X+Y suffices. Otherwise both counts are at least two, so all rows stay in P. If all rows have constant last slot digit, there are at least X+Y−q matched digits across the two sides. For each matched row the earlier `Palette.all_values` gives q binary values, reserved from other rows on that side by `Board.reserve`. Every other row pays at least one.

The remaining case has two rows on one side exchanging two digits and all q rows on the other side fixed. The following new argument eliminates its large apparent loss.

1. The earlier crossing lemma places both moving labels among the opposite fixed rows. Each label's own fixed digit must be one of its two moving choices. Otherwise take two opposite labels outside the pair. At each binary digit those two and the moving label must agree by selecting a binary line and using the split rule for two q-rows. The two outside labels can never split, contradicting binary injectivity.
2. Select the moving point with each of the two indicated digits at every column. Pair each selection with the fixed row of that digit opposite. This gives a valid one-label board because all points use just the two original labels. The same full-row theorem now forces q binary values in each selected row on either side.
3. The two selections cannot share a binary value on a side. A collision, together with the coinciding q-slot on the other side, would give a collinear triple using only the two labels. Both sets of q binary values are reserved for this prefix. Thus V≥2q and W≥2q, enough for the weighted inequality.

The obstruction has a remaining weakness. When X=1 and Y=q the proof only uses V+W≥q+1. Equality here requires a very cheap moving singleton facing all q fixed digits. The secant colorings from `orbit-ray-duet.md` give partial savings in such a pattern, yet they do not saturate this inequality. Resolving those singletons, or discovering different configurations with larger savings, is necessary for matching bounds.

## Lean verification

The files have prefix `TorusFiveArborOrbitRayWeigh` and namespace `Torus.Duplex.Ridge.Weighted`. See `WeighWeight` for `weight`, `WeighBound` for `necessary`, `WeighWidth` for `least_at` and `least_clog`, `WeighMany` for the infinite family, `WeighRaise` for `raises` and `upper_or_exception`, and `WeighCut` and `WeighNear` for the new cutoff interval. The 23 new modules passed targeted Lean checks with warnings as errors. The 68 named theorems in `TorusFiveArborOrbitRayWeighCheck.lean` reported only standard Lean axioms, recorded in `orbit-ray-weigh-axioms.txt`.
