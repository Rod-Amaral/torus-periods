// node cap.mjs 58           Print the period and its prime exponents.
// node cap.mjs 58 --csv     Stream 116 points on the 58 × P(58) torus.
import { once } from "node:events";

const [input, flag, ...rest] = process.argv.slice(2);
if (!/^\d+$/.test(input) || BigInt(input) < 2n || rest.length ||
    (flag !== undefined && flag !== "--csv")) {
  console.error("Usage: node cap.mjs WIDTH [--csv]   (integer WIDTH >= 2)");
  process.exit(1);
}
const m = BigInt(input);

function ceilLog(p, t) {
  let d = 0n;
  for (let power = 1n; power < t; power *= p) d++;
  return d;
}

// Trial division is intended for moderate widths. Periods can be much larger.
function* factor(n) {
  for (let p = 2n; p * p <= n; p += p === 2n ? 1n : 2n) {
    if (n % p) continue;
    let a = 0n;
    while (n % p === 0n) {
      n /= p;
      a++;
    }
    yield { p, a };
  }
  if (n > 1n) yield { p: n, a: 1n };
}

const parts = [...factor(m)].map(({ p, a }) => {
  const width = p ** a;
  const stride = p === 2n ? 2n : 3n;
  const b = ceilLog(p, 2n * m / width) + stride * a - 2n;
  return { p, a, b, width, height: p ** b, base: p ** stride };
});
const P = parts.reduce((prod, part) => prod * part.height, 1n);

// Bounds for the exponent in L(p^a). Equal bounds certify an exact answer.
function primary(p, a) {
  if (p === 2n) return [2n * a - 1n, 2n * a - 1n];
  // TorusFiveArborNineTimes and TorusFiveWeaveSteps.
  if (p === 3n && a >= 4n) return [2n * a + 2n, 5n * a / 2n];
  if (p === 5n && a === 3n) return [8n, 8n];
  const lo = a === 1n ? 2n : 2n * a + 1n;
  const hi = p === 5n ? 3n * a - 1n : 5n * a / 2n;
  return [lo, hi];
}

function bounds() {
  // Individual Lean theorems in tools/examples.lean, listed in docs/examples.md.
  const cases = new Map([
    [2_874n, [1_541_491_098_624n, 3_082_982_197_248n]],
    [2_994n, [1_672_904_254_464n, 3_345_808_508_928n]],
    [3_786n, [5_350_060_689_408n, 5_350_060_689_408n]],
    [4_098n, [6_268_179_105_792n, 6_268_179_105_792n]],
    [31_818n, [27_206_692_038_918_144n, 27_206_692_038_918_144n]],
    [31_854n, [27_268_292_076_650_496n, 27_268_292_076_650_496n]],
    [31_938n, [27_412_296_386_494_464n, 27_412_296_386_494_464n]],
    [31_998n, [27_515_388_797_927_424n, 27_515_388_797_927_424n]],
    [32_826n, [28_957_823_454_560_256n, 28_957_823_454_560_256n]],
    [118_194n, [4_505_075_699_898_580_992n, 4_505_075_699_898_580_992n]],
    [118_254n, [4_509_650_773_941_092_352n, 4_509_650_773_941_092_352n]],
    [2_840_258n, [353_249_199_743_949_521_027_072n, 353_249_199_743_949_521_027_072n]],
    [3_189_282n, [2_834_071_598_074_508_127_240_192n, 2_834_071_598_074_508_127_240_192n]],
    [4_952_806n, [3_352_099_886_504_363_589_369_856n, 3_352_099_886_504_363_589_369_856n]],
    [28_697_826n, [16_521_727_953_572_188_676_450_942_976n, 16_521_727_953_572_188_676_450_942_976n]],
    [28_699_674n, [16_523_855_859_450_429_417_745_022_976n, 16_523_855_859_450_429_417_745_022_976n]],
  ]);
  if (cases.has(m)) return cases.get(m);

  // Torus.twice_prime_iff includes the smaller exceptions.
  if (parts.length === 2 && parts[0].p === 2n && parts[0].a === 1n && parts[1].a === 1n) {
    const { p } = parts[1];
    const power = p <= 5n ? 2n : p === 7n ? 4n : p <= 13n ? 8n : 2n ** ceilLog(2n, p + 1n);
    const least = p === 3n ? 108n : power * p ** 2n;
    return [least, least];
  }
  // TorusFiveArborWeftPeriod gives a sufficient test for width 6p.
  if (parts.length === 3 && parts[0].width === 2n && parts[1].width === 3n &&
      parts[2].a === 1n && parts[2].p >= 41n) {
    const p = parts[2].p, t = p + 1n;
    const A = 2n ** ceilLog(2n, t), B = 3n ** ceilLog(3n, t);
    if (2n * A + 5n * B < 9n * t) {
      const low = 18n * A * B * p ** 2n;
      return [low, 3n * t <= 2n * A ? low : 2n * low];
    }
  }
  if (parts.length === 2 && parts[1].a === 1n) {
    const [{ p: q, a, width }, { p }] = parts;
    // Widths 12, 24 and 48 need additional proofs beyond the full-height test.
    if (q === 2n && p === 3n && a <= 4n) {
      const least = 27n * width ** 2n;
      return [least, least];
    }
    // TorusFiveResetPeriod.
    if (q === 2n && p >= 19n && 2n * width <= p ** 2n) {
      const least = 2n ** (2n * a - 2n + ceilLog(2n, p + 1n))
        * p ** (2n * width < p ? 2n : 3n);
      return [least, least];
    }
    // TorusFiveOrbitAll and the smaller ranges in the two-prime notes.
    if (q > 2n && a === 1n && (m >= 6400000000n || q >= 40000n ||
        (q >= 43n && p < 2n * q) || (q >= 29n && p >= 4n * q))) {
      const least = p < 2n * q ? m ** 3n : q ** (1n + ceilLog(q, p + 1n)) * p ** 2n;
      return [least, least];
    }
    // Torus.Linear.formula, including the new primary bounds for powers of three.
    if (p > 2n * width && ((q === 2n && p >= 17n) || p >= 12n * q + 4n)) {
      const multiplier = q ** (ceilLog(q, p + 1n) - 1n) * p ** 2n;
      return primary(q, a).map(e => q ** e * multiplier);
    }
  }
  // Torus.period_sandwich bounds the extra factors in a general product.
  let lower = 1n, upper = 1n;
  for (const { p, a, width } of parts) {
    const [lo, hi] = primary(p, a);
    lower *= p ** lo;
    upper *= p ** (hi + ceilLog(p, 2n * m / width) - 1n);
  }
  return [lower, upper];
}

function report() {
  console.log(`P(${m}) = ${P} = ${parts.map(({ p, b }) => `${p}^${b}`).join(" * ")}`);
  console.log(`--csv produces ${2n * m} points on the ${m} x ${P} torus.`);
  const [lower, upper] = bounds();
  if (lower === upper) {
    console.log(`Least period = ${upper}.`);
    return;
  }
  console.log(`Proved divisibilities: ${lower} | least period | ${upper}`);
  console.log("The general determinant sum is omitted here due to cost. See graph-work/all-widths.md.");
}

// Invert a unit modulo n using the extended Euclidean algorithm.
function inverse(a, n) {
  let r = n, u = 0n, v = 1n;
  while (a) {
    const q = r / a;
    [r, a] = [a, r % a];
    [u, v] = [v, u - q * v];
  }
  return (u % n + n) % n;
}

function digitMap(x, p, base) {
  let f = 0n, place = 1n;
  while (x) {
    const d = x % p;
    f += (d * d % p + p * d) * place;
    x /= p;
    place *= base;
  }
  return f;
}

async function csv() {
  // Each CRT weight is 1 modulo its own height and 0 modulo the others.
  let count = 2n;
  for (const part of parts) {
    const cofactor = P / part.height;
    part.weight = cofactor * inverse(cofactor, part.height);
    part.scale = part.p ** ceilLog(part.p, count);
    count *= part.width;
  }
  process.stdout.write("x,y\n");
  for (let x = 0n; x < m; x++) {
    for (let seed = 0n; seed < 2n; seed++) {
      // Reconstruct the label of the previous point in the product lift.
      // The global row x already specifies every local row via reduction.
      let label = seed, y = 0n;
      for (const { p, width, base, scale, weight } of parts) {
        const row = x % width;
        y += weight * (label + scale * digitMap(row, p, base));
        label = label * width + row;
      }
      if (!process.stdout.write(`${x},${y % P}\n`)) await once(process.stdout, "drain");
    }
  }
}

if (flag === "--csv") await csv();
else report();
