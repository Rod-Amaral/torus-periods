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

function report() {
  console.log(`P(${m}) = ${P} = ${parts.map(({ p, b }) => `${p}^${b}`).join(" * ")}`);
  console.log(`--csv produces ${2n * m} points on the ${m} x ${P} torus.`);
  const repeated = parts.reduce((prod, { p, a }) => p > 2n && a >= 2n ? prod * p : prod, 1n);
  const floor = m * m * repeated / (m % 2n === 0n ? 2n : 1n);
  // Each application of block_clip changes only the factor at p.
  let upper = P;
  for (const { p, a, width, height } of parts) {
    if (p < 7n || a < 3n) continue;
    const exponent = ceilLog(p, 2n * m / width) + 5n * a / 2n - 1n;
    upper = upper / height * p ** exponent;
  }
  if (upper < P) {
    console.log(`Shorter period from the two-digit construction = ${upper}.`);
  }
  if (upper === floor) {
    console.log(`Least period = ${upper} (the proved bounds coincide).`);
    return;
  }
  if (parts.length === 2 && parts.every(({ a }) => a === 1n)) {
    const [q, p] = parts.map(part => part.p);
    if (q === 2n ? p >= 29n : p > 8n * q ** 3n) {
      const e = ceilLog(q, p + 1n) + (q === 2n ? 0n : 1n);
      console.log(`Least period = ${q ** e * p ** 2n} = ${q}^${e} * ${p}^2`);
      return;
    }
  }
  console.log(`Proved divisibilities: ${floor} | least period | ${upper}`);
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
