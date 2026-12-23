import TorusFiveChainGridLabels
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

def right0 : ℕ := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100
def right1 : ℕ := right0 <<< 64
def right3 : ℕ := right0 <<< 65

def paired (a e:ℕ) := start false [(0,soft),(65,soft),(64,soft),(a,soft),(e,soft)]
    ([(right3,soft)]++List.replicate 2 (act1,soft)++
      List.replicate 2 (act0,soft)++List.replicate 2 (act3,soft)++[(act2,soft)]) [] fullBits

set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
theorem matched00 : paired 8 72=true:=by decide +kernel
theorem matched01 : paired 8 584=true:=by decide +kernel
theorem matched02 : paired 8 1096=true:=by decide +kernel
theorem matched03 : paired 8 1608=true:=by decide +kernel
theorem matched10 : paired 520 72=true:=by decide +kernel
theorem matched11 : paired 520 584=true:=by decide +kernel
theorem matched12 : paired 520 1096=true:=by decide +kernel
theorem matched13 : paired 520 1608=true:=by decide +kernel
theorem matched20 : paired 1032 72=true:=by decide +kernel
theorem matched21 : paired 1032 584=true:=by decide +kernel
theorem matched22 : paired 1032 1096=true:=by decide +kernel
theorem matched23 : paired 1032 1608=true:=by decide +kernel
theorem matched30 : paired 1544 72=true:=by decide +kernel
theorem matched31 : paired 1544 584=true:=by decide +kernel
theorem matched32 : paired 1544 1096=true:=by decide +kernel
theorem matched33 : paired 1544 1608=true:=by decide +kernel

theorem all_paired {a e:ℕ} (u:a=8 ∨ a=520 ∨ a=1032 ∨ a=1544)
    (v:e=72 ∨ e=584 ∨ e=1096 ∨ e=1608) : paired a e=true:=by
  rcases u with rfl|rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl|rfl
  · exact matched00
  · exact matched01
  · exact matched02
  · exact matched03
  · exact matched10
  · exact matched11
  · exact matched12
  · exact matched13
  · exact matched20
  · exact matched21
  · exact matched22
  · exact matched23
  · exact matched30
  · exact matched31
  · exact matched32
  · exact matched33

#print axioms all_paired
end Torus.Chain
