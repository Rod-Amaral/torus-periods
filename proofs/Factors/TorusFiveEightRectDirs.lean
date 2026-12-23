import TorusFiveEightRectTable
import TorusFiveEightSquare

/-! Counting directions of orders 16 and 8 through a point. -/
namespace Torus.Rectangle8
open Finset

abbrev J := ZMod 16
abbrev P := ZMod 2
abbrev I := Fin 12
abbrev V := H × J
abbrev red : J →+* H := ZMod.castHom (show 8 ∣ 16 by decide) H
abbrev px : H →+* P := ZMod.castHom (show 2 ∣ 8 by decide) P
abbrev py : J →+* P := ZMod.castHom (show 2 ∣ 16 by decide) P

def long (v : V) := univ.filter (fun t : H => v.1=t*red v.2)
def short (v : V) := univ.filter (fun t : H => v.2=2*(t.val:J)*(v.1.val:J))

theorem eight : Fintype.card H = 8 := ZMod.card _

set_option maxHeartbeats 2600000

theorem across : ∀ v : V, py v.2≠0 → 1 ≤ (long v).card := by decide +kernel

theorem next : ∀ v : V, py v.2=0 → px v.1=0 → 4*v.2≠0 →
    2 ≤ (long v).card := by decide +kernel

theorem range : ∀ v : V, py v.2=0 → (long v).card < 4 →
    (px v.1=0 → 4*v.2=0) →
    1 ≤ (short v).card ∧ (px v.1=0 → 2 ≤ (short v).card) ∧
    (2*v.1=0 → 4 ≤ (short v).card) := by decide +kernel

theorem levels : ∀ a b : J, py a=0 → py b=0 → 4*a≠0 → 4*b≠0 → 4*a=4*b :=
  by decide +kernel

theorem horiz : ∀ a b : H, px a=0 → px b=0 → 2*a=0 ∨ 2*b=0 ∨ 2*(b-a)=0 :=
  by decide +kernel

theorem unit : ∀ a : H, a ≠ 0 → 2*a ≠ 0 → ∃ b : H, b*b=1 ∧ (b*a=1 ∨ b*a=2) :=
  by decide +kernel

theorem normal : ∀ v : V, py v.2=0 → (long v).card=0 → ∃ t, t ∈ short v :=
  by decide +kernel

theorem odd : ∀ a : H, (2*a+1)*(2*a+1)=1 := by decide +kernel

theorem two_only : ∀ a b : H, a≠0 → b≠0 → a≠b → 2*a≠0 ∨ 2*b≠0 :=
  by decide +kernel

#print axioms range
end Torus.Rectangle8
