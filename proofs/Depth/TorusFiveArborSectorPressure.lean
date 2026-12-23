import TorusFiveArborSectorLeaf
namespace Torus.Pencil.Arbor.Depth.Sector
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}

theorem price (M:Shield 3 (k+t+1) t D z f A) (O:OpenLevels 3 (k+t) t D z f A)
    (H:Feasible 3 (k+t+1) n z) (T:Tint 3 (k+t+1) t z f)
    (G:Uniform k A t f) (V:Lit k A t f) (J:t<D)
    (X:x<3^(k+t+1)) (C:f x=A) (b:ℕ):
    (6*k+3+4*t)*3^(k+t)≤3*Duet.late (k+t+1) b D z x:=by
  induction t generalizing n z f x with
  | zero=>
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    have P:=late_charge H.lip (align M O H T G V J) (i:=i) U C b
    rw [G.count,add_zero,solid T H.lip U C] at P
    have W:=late_all (Lip.sub H.lip i) U (finish O H T G U C) b
    rw [show 6*k+3+4*0=3*(2*k)+3 by omega,add_mul,mul_assoc]
    simp only [add_zero] at W ⊢
    omega
  | succ t ih=>
    have h:=H.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    have P:=late_charge H.lip (align M O H T G V J) (i:=i) U C b
    have K:=ih (M.down H T (V i).1) (O.step H T (G.outside i)) (H.restrict i)
      (T.down H.lip i) (G.down i) (V i).2 (by omega) U C
    rw [G.count,←add_assoc k t 1,(G.down i).count,pow_succ' 3 (k+t)] at P
    rw [←add_assoc k t 1,pow_succ' 3 (k+t),mul_left_comm _ 3,
      show 6*k+3+4*(t+1)=6*k+3+4*t+4 by omega,add_mul]
    omega
end Torus.Pencil.Arbor.Depth.Sector
