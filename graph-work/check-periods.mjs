// Sample the command-line interface against the stated theorems.
// Run from any directory with Node.js. The Lean proofs are independent.
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'

const program = fileURLToPath(new URL('../cap.mjs', import.meta.url))
const exact = new Map([
  [4,8n], [6,108n], [10,50n], [14,196n], [22,968n], [26,1352n],
  [34,9248n], [38,11552n], [46,16928n], [58,26912n], [62,30752n],
  [68,36992n], [76,46208n], [92,67712n], [136,147968n], [152,184832n],
  [184,270848n], [123,408483n], [369,11029041n], [335,2805625n],
  [1675,350703125n], [4949,8400962143n], [1507,274796929n],
  [9,243n], [25,3125n], [27,2187n], [125,390625n], [343,823543n],
  [531,22838841n], [1593,205549569n], [31375,3076220703125n],
  [78875,97207275390625n], [1024,524288n],
])
const run = m => execFileSync(process.execPath, [program, String(m)], { encoding: 'utf8' })
for (const [m, expected] of exact) {
  const report = run(m)
  const match = report.match(/^Least period = (\d+)\./m)
  assert.ok(match, report)
  assert.equal(BigInt(match[1]), expected, 'width ' + m)
  assert.equal(BigInt(report.match(/^P\(\d+\) = (\d+)/)[1]) % expected, 0n)
}
console.log(exact.size, 'known least periods matched.')
for (const [m,low,high] of [[81,3n**9n,3n**10n], [625,5n**9n,5n**11n]]) {
  const report = run(m)
  assert.ok(report.includes(low + ' | least period | ' + high), report)
  assert.doesNotMatch(report, /^Least period =/m)
}
console.log('Both unresolved fourth powers were reported as bounds.')
