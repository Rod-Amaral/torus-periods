import TorusFiveArborWaveInflate
namespace Torus.Pencil.Arbor.Depth.Wave
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}

theorem toll (H:Feasible 3 3 (b+4) z) (E:Account 3 3 b 2 z C)
    (Q:¬Quiet 3 3 z) (B:3≤b) (R:r≠0):
    ∃x<27,63+C 0 1 r<(∑w∈Allowed 3 (b+1),C x w.1 w.2):=by
  by_contra! D
  obtain ⟨P,_,_⟩:=Globe.first H E Q B
  have K:∀x<27,C 0 1 r≤C x 1 r:=by
    intro x X
    exact (E.local_eq (P.lower (by decide:1≤2) 0 (by decide) x X) r).le
  have A:=add_extra E B R K D
  obtain ⟨_,X,Y,U⟩:=Globe.front B H A Q
  unfold increase at X Y U
  rcases Trio.cases3 r with V|V|V
  · contradiction
  · subst r
    rw [ite_eq_left rfl] at U
    omega
  subst r
  rw [ite_eq_left rfl] at U
  omega

theorem clear (H:Feasible 3 3 (3+(b+1)) z) (Q:¬Quiet 3 3 z)
    (D:∀x<27,waste 3 3 b z x≤16) (R:r≠0):
    minimumPolicy 3 3 z 0 1 r=6 ∧ ∃x<27,16≤waste 3 3 b z x:=by
  have B:=supported (a:=0) H
  have E:Account 3 3 b 2 z (minimumPolicy 3 3 z):=minimum_valid (a:=2) H (by
    intro x X;exact (D x X).trans (by decide))
  have J:Feasible 3 3 (b+4) z:=by rwa [show b+4=3+(b+1) by omega]
  have K:6≤minimumPolicy 3 3 z 0 1 r:=by
    obtain ⟨_,X,Y⟩:=Globe.first J E Q B
    rcases Trio.cases3 r with L|L|L
    · contradiction
    · exact L.symm ▸ X
    exact L.symm ▸ Y
  obtain ⟨x,X,U⟩:=toll J E Q B R
  have W:=U.trans_le (totals (a:=2) (x:=x) H)
  have:=D x X
  norm_num only at W
  exact ⟨by omega,x,X,by omega⟩

theorem short27 (H:Feasible 3 3 (3+(b+1)) z):∃x<27,16≤waste 3 3 b z x:=by
  induction b generalizing z with
  | zero=>have:=supported (a:=0) H;omega
  | succ b ih=>
    by_cases Q:Quiet 3 3 z
    · obtain ⟨x,X,W⟩:=ih (H.cut Q)
      exact ⟨x,X,W.trans (waste_shift H.lip Q X b)⟩
    by_contra! R
    obtain ⟨_,x,X,U⟩:=clear H Q (fun x X=>(R x X).le) one_ne_zero
    exact (R x X).not_ge U

theorem short_all (H:Feasible 3 (a+3) (a+3+(b+1)) z):
    ∃x<3^(a+3),16*3^a≤waste 3 (a+3) b z x:=by
  induction a generalizing z with
  | zero=>simpa using short27 H
  | succ a ih=>
    rw [show a+1+3+(b+1)=a+3+(b+1)+1 by omega] at H
    obtain ⟨x,X,W⟩:=ih (H.restrict 0)
    refine ⟨put (0:F) x,put_lt 0 X,?_⟩
    rw [pow_succ',mul_left_comm]
    exact (Nat.mul_le_mul_left 3 W).trans (waste_branch H.lip 0 (a+3) b x)

end Torus.Pencil.Arbor.Depth.Wave
