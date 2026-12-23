import TorusFiveArborFillUnique
import TorusFiveArborTiltDense
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


def Works (m k d:ℕ) :=
  ∀(α:Type) (f:α→Point) (V:Finset α),
    Abundant m k d f V → V.card<m*k → ∃P,Hole m k f V P

theorem Works.complete (R:Works m k d) (hm:0<m) (H:Abundant m k d f V)
    (J:V.card+b=m*k) : ∃(κ:Type) (g:κ→Point) (U:Finset κ),U.card=b ∧ Supplied m k f V g U :=by
  induction b generalizing ι with
  | zero=>
    refine ⟨Unit,fun _=>(0,0),∅,card_empty,?_⟩
    intro t c
    have X:=H.1 t c
    have Y:=(short (t:=t) (c:=c) hm H.1).mt (by omega)
    rw [show pick m _ (fun _:Unit=>((0,0):Point)) ∅=∅ from filter_empty _,card_empty]
    omega
  | succ b ih=>
    obtain ⟨P,G⟩:=R _ f V H (by omega)
    obtain ⟨κ,g,U,W,A⟩:=ih (G.add H) (by rw [plus_card];omega)
    refine ⟨Option κ,extra g P,plus U,by rw [plus_card,W],?_⟩
    intro t c
    have Z:=A t c
    rw [plus_pick] at Z ⊢
    omega


theorem Works.finish (R:Works m k d) (hm:0<m) (A:Abundant m k d f V) :
    ∃(κ:Type) (g:κ→Point) (U:Finset κ),V.card+U.card=m*k ∧ U.card≤d ∧ Supplied m k f V g U:=by
  have B:=bound_sum hm A.1
  obtain ⟨κ,g,U,W,H⟩:=R.complete hm A (b:=m*k-V.card) (by omega)
  exact ⟨κ,g,U,by omega,by rw [W]; exact Nat.sub_le_iff_le_add'.mpr A.2,H⟩

theorem Works.on_line (R:Works m k d) (hm:0<m) (A:Abundant m k d f V)
    (J:(pick m (fun y=>t*y+c) f V).card<k):
    ∃P,Hole m k f V P ∧ Pass m t c P :=by
  obtain ⟨κ,g,U,_,_,H⟩:=R.finish hm A
  obtain ⟨i,I,X⟩:=H.short_iff.mp J
  exact ⟨g i,H.member I,X⟩

theorem Works.restore (hm:0<m) (hn:0<n) (co:m.Coprime n) (R:Works n k d)
    (H:Abundant (m*n) k d f V) (J:Focus n (m*k) f V P x y)
    (K:(pick m (fun h=>t*h+c) f (pick n (fun h=>x*h+y) f V)).card<k) :
    Hole n k f (pick m (fun h=>t*h+c) f V) P:=by
  rw [pick_comm] at K
  obtain ⟨Q,A,B⟩:=R.on_line hn (H.reduce hm hn co t c) K
  have E:=J.2.2 _ (global hm co H A) B
  exact fun _ _ U=>A _ _ (U.move E)

end Torus.Projection.Energy.Fill
