import TorusAll

/-! A two-digit block at 7 that can be repeated after five output digits. -/
namespace Torus.Seven
open Digits

def table : Array ℕ :=
  #[49,50,53,51,247,249,246,343,1030,1719,345,639,2013,1324,1372,1716,2062,
    1374,1668,2356,2010,1078,736,396,1080,1276,592,932,1764,393,1425,1766,
    1962,1621,589,1029,687,347,1031,1325,641,981,2058,1373,690,2060,2354,984,1667]

def code (x : ℕ) : ℤ := table[x]?.getD 0

def factor (x y : ℕ) : ℤ := if x % 7 = y % 7 then 7 else 1

/-- All two-digit differences have output order at least that of their
input and at most two more. -/
theorem pairs : ∀ a b : Fin 49, a ≠ b →
    factor a b ∣ code b - code a ∧ ¬ 343 * factor a b ∣ code b - code a := by
  decide +kernel

def scale (a b c : ℕ) : ℤ :=
  Nat.gcd 2401 (Int.gcd (code b-code a) (code c-code a))

def Test (a b c : ℕ) : Prop :=
  let d := scale a b c
  d ∣ code b-code a ∧ d ∣ code c-code a ∧
  49*d ∣ 2401*((b:ℤ)-a) ∧ 49*d ∣ 2401*((c:ℤ)-a) ∧
  ¬ 49*d ∣ ((b:ℤ)-a)*(code c-code a) - ((c:ℤ)-a)*(code b-code a)

instance (a b c : ℕ) : Decidable (Test a b c) := by unfold Test; infer_instance

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem triples : ∀ a b c : Fin 49, a < b → b < c → Test a b c := by
  decide +kernel

#print axioms triples
end Torus.Seven
