import TorusFiveArborOrbitRaySeamSpan
namespace Torus.Duplex.Twist
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p:ℕ}


abbrev F:=Fin 17
abbrev B:=Fin 2
abbrev Tail:=Fin 15

def live (u:F):Prop:=u.val<2
instance (u:F):Decidable (live u):=by unfold live;infer_instance

def colour (u:F):B:=if ∃v:F,v^2=u^2-6 then 0 else 1

theorem nonsquare (u:F):u^2≠6:=by
  revert u
  decide +kernel

theorem colour_on (u:F) (U:live u):colour u=1:=by
  revert u
  decide +kernel

theorem colour_edge (u v w:F) (U:live u) (D:v≠w)
    (H:(w-v)*(6-v^2)=(w^2-v^2)*(u-v)):colour v≠colour w:=by
  revert u v w
  decide +kernel

theorem regular (u v w:F) (D:u≠v)
    (H:(v-u)*(w^2-u^2)=(v^2-u^2)*(w-u)):w=u ∨ w=v:=by
  revert u v w
  decide +kernel

end Torus.Duplex.Twist
