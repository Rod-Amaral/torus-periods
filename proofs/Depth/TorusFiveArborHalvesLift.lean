import TorusFiveArborHalvesLeaf
namespace Torus.Pencil.Arbor.Depth.Halves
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

theorem difference (G:Heavy k (t+1) f A) (V:Heavy k t (f ∘ put i) A):
    groupSize 3 (k+t+1) f A=groupSize 3 (k+t) (f ∘ put i) A+3^(k+t):=by
  unfold Heavy at G V
  rw [←add_assoc k t 1,pow_succ' 3 (k+t)] at G
  omega

theorem climb (H:Lip 3 z) (P:PartialPrefix 3 (k+t+1) D z f A)
    (G:Heavy k (t+1) f A) (V:Heavy k t (f ∘ put i) A)
    (X:x<3^(k+t)) (C:f (put i x)=A)
    (K:(2*k+t)*3^(k+t)≤3*Duet.late (k+t) b D (child z i) x):
    (2*k+(t+1))*3^(k+t)≤Duet.late (k+t+1) b D z (put i x):=by
  have E:=late_charge H P (i:=i) X C b
  rw [difference G V] at E
  rw [←add_assoc (2*k) t 1,add_mul,one_mul]
  omega

theorem pressure (M:Limit k t D z f A) (H:Feasible 3 (k+t+1) n z)
    (T:Tint 3 (k+t+1) t z f) (G:Balanced k A (t+1) f)
    (V:Binary (k+t+1) f A B) (N:A≠B) (J:t<D) (U:Heavy k (t+1) f A) (b:ℕ):
    ∃x<3^(k+t+1),f x=A ∧ (2*k+(t+1))*3^(k+t)≤Duet.late (k+t+1) b D z x:=by
  induction t generalizing n z f with
  | zero=>
    obtain ⟨i,I⟩:=G.major
    have X:=Nat.pow_pos (by decide:0<3) (n:=k)
    have C:f (put i 0)=A:=I.full 0 X
    have W:=late_all (Lip.sub H.lip i) X (finish M H T G X C) b
    exact ⟨put i 0,put_lt i X,C,climb H.lip (aligned M H T G V N J) U I X C W⟩
  | succ t ih=>
    have h:=H.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    obtain ⟨i,I⟩:=G.major
    obtain ⟨x,X,C,K⟩:=ih (M.down H T G V N i) (H.restrict i) (T.down H.lip i)
      (G.down i) (V.down i) (by omega) I
    refine ⟨put i x,put_lt i X,C,climb H.lip (aligned M H T G V N J) U I X C ?_⟩
    rw [←add_assoc k t 1,pow_succ' 3 (k+t),mul_left_comm]
    exact Nat.mul_le_mul_left 3 K
end Torus.Pencil.Arbor.Depth.Halves
