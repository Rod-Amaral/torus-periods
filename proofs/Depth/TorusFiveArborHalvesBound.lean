import TorusFiveArborHalvesNode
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

def Limit (k t D:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  ∀d:ℕ,t<d→d<D→∀x<3^(k+t+1),f x=A→∀r:F,r≠0→
    6*load (k+t+1) d r z x≤3*3^(k+t)+3^k

theorem Limit.down (M:Limit k (t+1) D z f A) (H:Feasible 3 (k+t+2) n z)
    (T:Tint 3 (k+t+2) (t+1) z f)
    (G:Balanced k A (t+1+1) f) (V:Binary (k+t+2) f A B) (N:A≠B) (i:F):
    Limit k t D (child z i) (f ∘ put i) A:=by
  intro d J W x X C r R
  by_cases E:d=t+1
  · subst d
    let q:=(3^(k+t+1)+3^k)/2
    have Q (l:F) (_:l≠i):groupSize 3 (k+t+1) (f ∘ put l) A≤q:=by
      have L:2*groupSize 3 (k+t+1) (f ∘ put l) A≤3^(k+t+1)+3^k:=(G.down l).bound
      unfold q
      omega
    have L:=(Duet.reset V N H T Q).bound x X C r R
    unfold q at L
    rw [pow_succ' 3 (k+t)] at L
    omega
  have P:=M d (by omega) W _ (put_lt i X) C r R
  rw [←add_assoc k t 1,load_step H.lip,pow_succ' 3 (k+t)] at P
  have :=Nat.pow_pos (by decide:0<3) (n:=k)
  omega

theorem Limit.opened (M:Limit k t D z f A):OpenLevels 3 (k+t) t D z f A:=by
  intro d J W
  refine ⟨1,one_ne_zero,?_⟩
  intro x X C
  have K:=M d J W x X C 1 one_ne_zero
  have P:3^k≤3^(k+t):=Nat.pow_le_pow_right (by decide) (by omega)
  have :=Nat.pow_pos (by decide:0<3) (n:=k)
  omega

theorem Balanced.varies (G:Balanced k A (t+1) f):
    ∃y<3^(k+t+1),f y≠A:=by
  have H:2*groupSize 3 (k+t+1) f A≤3^(k+t+1)+3^k:=G.bound
  have K:=away_sum 3 (k+t+1) f A
  have P:3^k≤3^(k+t):=Nat.pow_le_pow_right (by decide) (by omega)
  have Q:=Nat.pow_pos (by decide:0<3) (n:=k)
  rw [pow_succ' 3 (k+t)] at H K
  obtain ⟨y,Y⟩:=card_pos.mp (show 0<away 3 (k+t+1) f A by omega)
  obtain ⟨W,V⟩:=mem_filter.mp Y
  exact ⟨y,mem_range.mp W,V⟩
end Torus.Pencil.Arbor.Depth.Halves
