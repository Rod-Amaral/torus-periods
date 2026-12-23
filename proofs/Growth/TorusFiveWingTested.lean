import TorusFiveWingGranular
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def Tested (v:Vec) (x y w:ℕ):Prop :=
   deck v.1≠[] ∧ deck v.2.1≠[] ∧ deck v.2.2≠[] ∧
   ∀a∈deck v.1,∀b∈deck v.2.1,∀c∈deck v.2.2,
     ¬payable (trio a b c) x y w ∧ ¬payable (trio a b c) y x w
set_option synthInstance.maxSize 5000
instance (v:Vec) (x y w:ℕ):Decidable (Tested v x y w):=by unfold Tested;infer_instance
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem cut0 : Tested (1794,1794,1797) 4 6 2:=by decide +kernel
theorem cut1 : Tested (357,1794,1794) 4 6 2:=by decide +kernel
theorem cut2 : Tested (354,1794,1797) 4 6 2:=by decide +kernel
theorem cut3 : Tested (21,1793,1793) 4 6 5:=by decide +kernel
theorem cut4 : Tested (354,357,1794) 2 6 5:=by decide +kernel
theorem cut5 : Tested (18,353,1793) 4 6 5:=by decide +kernel
theorem cut6 : Tested (1794,1794,1797) 2 4 6:=by decide +kernel
theorem cut7 : Tested (1779,1779,3557) 1 4 4:=by decide +kernel
theorem cut8 : Tested (3738,3738,3738) 4 4 7:=by decide +kernel
theorem cut9 : Tested (1797,1797,1797) 4 6 2:=by decide +kernel
theorem cut10 : Tested (3562,3562,3562) 2 4 7:=by decide +kernel
theorem cut11 : Tested (3559,3559,3562) 1 3 7:=by decide +kernel
theorem cut12 : Tested (357,1797,1797) 2 4 6:=by decide +kernel
theorem cut13 : Tested (354,354,1797) 2 6 6:=by decide +kernel
theorem cut14 : Tested (357,1794,1794) 2 4 6:=by decide +kernel
theorem cut15 : Tested (18,1793,1793) 2 4 9:=by decide +kernel
theorem cut16 : Tested (1797,1797,1797) 2 4 6:=by decide +kernel
theorem cut17 : Tested (21,353,1793) 4 6 5:=by decide +kernel
theorem cut19 : Tested (3738,3738,3738) 3 3 10:=by decide +kernel
theorem cut20 : Tested (18,1793,1793) 2 7 5:=by decide +kernel
theorem cut21 : Tested (357,1797,1797) 4 6 2:=by decide +kernel
theorem cut22 : Tested (3562,3562,3562) 0 6 4:=by decide +kernel
theorem cut23 : Tested (0,1793,1793) 6 6 6:=by decide +kernel
theorem cut24 : Tested (3562,3562,3562) 0 2 11:=by decide +kernel
theorem cut25 : Tested (0,353,1793) 6 6 6:=by decide +kernel
theorem cut26 : Tested (21,1793,1953) 1 5 6:=by decide +kernel
theorem cut27 : Tested (18,1793,1793) 4 6 5:=by decide +kernel
theorem cut28 : Tested (19,1953,1953) 1 4 6:=by decide +kernel
theorem cut29 : Tested (886,1787,3559) 4 4 0:=by decide +kernel
theorem cut30 : Tested (886,1963,3559) 1 4 0:=by decide +kernel
theorem cut31 : Tested (890,3563,3563) 3 4 7:=by decide +kernel
theorem cut32 : Tested (887,3563,3563) 3 4 7:=by decide +kernel
theorem cut33 : Tested (0,1781,1957) 5 5 4:=by decide +kernel
theorem cut34 : Tested (0,1782,3557) 4 4 4:=by decide +kernel
theorem cut35 : Tested (890,3563,3563) 0 6 0:=by decide +kernel
theorem cut36 : Tested (887,3563,3563) 0 6 0:=by decide +kernel
theorem cut37 : Tested (886,3559,3562) 1 4 0:=by decide +kernel
theorem cut38 : Tested (886,3559,3559) 0 4 0:=by decide +kernel
theorem cut39 : Tested (79,79,719) 0 7 0:=by decide +kernel
theorem cut40 : Tested (1953,1953,1953) 1 4 2:=by decide +kernel
theorem cut41 : Tested (0,719,719) 0 7 0:=by decide +kernel
theorem cut42 : Tested (0,0,711) 0 1 1:=by decide +kernel
theorem cut43 : Tested (0,719,719) 0 4 7:=by decide +kernel
theorem cut44 : Tested (79,79,719) 1 4 7:=by decide +kernel
theorem cut45 : Tested (1793,1793,1953) 1 5 3:=by decide +kernel
theorem cut47 : Tested (1792,1792,1952) 1 5 3:=by decide +kernel
theorem cut48 : Tested (1952,1952,1952) 1 5 0:=by decide +kernel
theorem cut50 : Tested (1952,1952,1952) 0 4 6:=by decide +kernel
theorem cut51 : Tested (1792,1792,1952) 5 5 0:=by decide +kernel
theorem cut52 : Tested (1952,1952,1952) 1 1 3:=by decide +kernel
theorem cut53 : Tested (1792,1952,1952) 1 1 4:=by decide +kernel

#print axioms cut0
#print axioms cut8
#print axioms cut53

end Torus.Pencil.Fuse.Wing
