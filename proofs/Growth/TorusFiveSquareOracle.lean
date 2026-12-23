import TorusFiveSquareMenu
namespace Torus.Sixteen
open Finset
open scoped Classical
variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem forbid_all : ∀a:Fin 9,forbid a.val=true:=by decide +kernel

#print axioms forbid_all

end Torus.Sixteen
