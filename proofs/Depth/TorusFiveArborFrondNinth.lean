import TorusFiveArborFrondBoth
import TorusFiveArborBarrierRate
import TorusFiveArborBarrierCount
namespace Torus.Pencil.Arbor.Depth.Frond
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

open Torus.Pencil.Arbor.Depth.Fringe
local notation "Trial" => Torus.Pencil.Arbor.Depth.Fringe.Stage

theorem ninth (S:Large a K c) (W:2*(a+2)+c≤heightIndex 3 (a+2))
    (G:Trial a (d+1) c t z f)
    (N:Alone (a+t+1) (d+1) z f B) (M:Moves 3 (a+t+2) f)
    (P:PartialPrefix 3 (a+t+2) (d+1) z f B)
    (Q:∀i:F,Gentle (a+t) d (child z i) (f ∘ put i) B):
    9*groupSize 3 (a+t+2) f B≤3^(a+t+2):=by
  induction t generalizing z f with
  | zero=>
    have F₀:Solid 3 (a+2) f B:=fun x X=>N _ ⟨x,X,rfl,G.all M X⟩
    obtain ⟨x,X,y,Y,L⟩:=M
    exact False.elim (L ((F₀ _ X).trans (F₀ _ Y).symm))
  | succ t ih=>
    change 9*groupSize 3 (a+t+2+1) f B≤3^(a+t+2+1)
    obtain ⟨i,X⟩:=Density.peak f B (a+t+2)
    by_contra! L
    have H₀:0<3^(a+t+2+1):=by positivity
    have U:=shown (by omega:0<groupSize 3 (a+t+2) (f ∘ put i) B)
    by_cases V:∃l:F,l≠i ∧ Present 3 (a+t+2) (f ∘ put l) B
    · obtain ⟨l,I,R⟩:=V
      obtain ⟨Y,Z,K₀⟩:=supported G W N M P I R U
      have T:=ih Y (fun C E=>N C (E.up G.good)) Z K₀ ((Q i).down Y.good.lip)
      rw [pow_succ'] at L
      omega
    have A:∀l:F,l≠i → ∀x<3^(a+t+2),f (put l x)≠B:=fun l I u R C=>V ⟨l,I,u,R,C⟩
    have J:=(G.room B).lock G.good G.tint G.small A
    have O:PartialPrefix 3 (a+t+2) d (child z i) (f ∘ put i) B:=by
      intro x X C y Y E
      have Z:=P _ (put_lt i X) C _ (put_lt i Y) E
      rw [dy G.good.lip,pow_succ'] at Z
      exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp Z
    have F₀:=third S ((dry G W).down i) J (G.tint.down G.good.lip i) O (Q i)
    rw [Density.count,sum_eq_single_of_mem i (mem_univ _) ?_,pow_succ',pow_succ'] at L
    · omega
    intro l _ I
    by_contra C
    exact V ⟨l,I,shown (Nat.pos_of_ne_zero C)⟩

end Torus.Pencil.Arbor.Depth.Frond
