import TorusFiveArborFringeStage
import TorusFiveArborBarrierCount
namespace Torus.Pencil.Arbor.Depth.Fringe
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t u m j q r e v w D K c : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h A B C : F} {f:ℕ → F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Chain.Divide Torus.Chain.Canopy.Jump Torus.Chain.Canopy.Energy
variable {U:Finset ℕ}

def Shared (m D:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (i:F):Prop:=
  ∀A:F,Appears m D (child z i) (f ∘ put i) A →
    ∃l:F,l≠i ∧ Appears m D (child z l) (f ∘ put l) A

theorem Joined.down (V:Joined (m+1) D z f) (H:Feasible 3 (m+2) n z)
    (S:Shared m D z f i):Joined m D (child z i) (f ∘ put i):=by
  intro x X M y Y N C
  obtain ⟨l,I,u,U,E,L⟩:=S _ ⟨x,X,rfl,M⟩
  have P:=V _ (put_lt i X) (M.up H) _ (put_lt l U) (L.up H) E.symm
  have Q:=V _ (put_lt i Y) (N.up H) _ (put_lt l U) (L.up H) (C.symm.trans E.symm)
  obtain ⟨_,K⟩:=M
  obtain ⟨_,J⟩:=N
  have Z:=dvd_sub (Filled.extra H K I U P) (Filled.extra H J I U Q)
  rw [sub_sub_sub_cancel_left,dy H.lip,pow_succ'] at Z
  exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp Z

theorem joined_first (T:Tint 3 (m+1) t z f):Joined m (t+1) z f:=
  fun _ X _ _ Y _ N=>(T.diff X Y).mp N

end Torus.Pencil.Arbor.Depth.Fringe
