// Check the command-line interface against the stated theorems.
// The Python fallback reads the same fixture without requiring Node.js.
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'

const program = fileURLToPath(new URL('../cap.mjs', import.meta.url))
const fixture = new URL('../checks/period-cases.csv', import.meta.url)
const [header, ...rows] = readFileSync(fixture, 'utf8').trim().split(/\r?\n/)
assert.equal(header, 'width,divisor,multiple')
const exact = new Set(), bounds = new Set()
for (const row of rows) {
  const [m, low, high] = row.split(',').map(BigInt)
  assert(!exact.has(m) && !bounds.has(m), 'Duplicate width ' + m)
  const report = execFileSync(process.execPath, [program, String(m)], { encoding: 'utf8' })
  const period = BigInt(report.match(/^P\(\d+\) = (\d+)/)[1])
  assert.equal(period % high, 0n)
  assert.equal(high % low, 0n)
  if (low === high) {
    const match = report.match(/^Least period = (\d+)\.$/m)
    assert.ok(match, report)
    assert.equal(BigInt(match[1]), low, 'width ' + m)
    exact.add(m)
  } else {
    assert.ok(report.includes(low + ' | least period | ' + high), report)
    assert.doesNotMatch(report, /^Least period =/m)
    bounds.add(m)
  }
}
assert.equal(exact.size, 64)
assert.deepEqual(bounds, new Set([625n, 729n, 2874n, 2994n]))
console.log(exact.size, 'known least periods matched.')
console.log('Widths 625, 729, 2874 and 2994 were reported as bounds.')
