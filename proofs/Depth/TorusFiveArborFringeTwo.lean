import TorusFiveArborFringeLimit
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


theorem Rich.includes (V:Rich m D z f) (C₀:¬ Appears m D z f C) (I:A≠C):
    Appears m D z f A:=by
  obtain ⟨B,U,N,E,J⟩:=V
  have K:B≠C:=fun Q=>C₀ (Q ▸ E)
  have L:U≠C:=fun Q=>C₀ (Q ▸ J)
  rcases (show ∀a b c u:F,b≠u→b≠c→u≠c→a≠c→a=b∨a=u by decide)
    A B C U N K L I with rfl|rfl
  · exact E
  exact J

theorem inherit_miss (H:Feasible 3 (m+2) n z)
    (L:¬Appears (m+1) D z f C) (i:F):¬Appears m D (child z i) (f ∘ put i) C:=
  fun W=>L (W.up H)

theorem covered (H:Feasible 3 (m+2) n z)
    (L:¬Appears (m+1) D z f C) (I:l≠i)
    (X:Rich m D (child z l) (f ∘ put l)):Shared m D z f i:=by
  intro A Y
  exact ⟨l,I,X.includes (inherit_miss H L l)
    (fun E=>inherit_miss H L i (E ▸ Y))⟩

theorem two_cost {x y z u:ℕ} (X:x≤u) (Y:y≤u) (Z:z≤u)
    (P:u<3*x→9*x≤5*u ∨ (3*y≤u ∧ 3*z≤u))
    (Q:u<3*y→9*y≤5*u ∨ (3*x≤u ∧ 3*z≤u))
    (V:u<3*z→9*z≤5*u ∨ (3*x≤u ∧ 3*y≤u)):
    9*(x+y+z)≤5*(3*u):=by omega

theorem positive {x u:ℕ} (X:u<3*x):0<x:=by omega

theorem two (S:Large a K c) (G:Stage a D c t z f)
    (J:Joined (a+t+1) D z f) (L:¬Appears (a+t+1) D z f C):
    9*mass a t f≤5*3^t:=by
  induction t generalizing z f with
  | zero=>rw [G.terminal S J];decide
  | succ t ih=>
    have F₀ (i l:F) (I:l≠i) (X:3^t<3*mass a t (f ∘ put i))
        (Y:3^t<3*mass a t (f ∘ put l)):
        9*mass a t (f ∘ put i)≤5*3^t:=by
      have W:=G.down I (positive Y)
      have V:=G.down I.symm (positive X)
      exact ih W (J.down G.good (covered G.good L I (V.rich Y))) (inherit_miss G.good L i)
    have Q (i l h:F) (I:l≠i) (U:h≠i) (X:3^t<3*mass a t (f ∘ put i)):
        9*mass a t (f ∘ put i)≤5*3^t ∨
        (3*mass a t (f ∘ put l)≤3^t ∧ 3*mass a t (f ∘ put h)≤3^t):=by
      have :=F₀ i l I X
      have :=F₀ i h U X
      omega
    rw [mass,triples,pow_succ']
    exact two_cost (low _ _ _) (low _ _ _) (low _ _ _)
      (Q 0 1 2 (by decide) (by decide)) (Q 1 0 2 (by decide) (by decide))
      (Q 2 0 1 (by decide) (by decide))

end Torus.Pencil.Arbor.Depth.Fringe
