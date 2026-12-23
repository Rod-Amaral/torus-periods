import TorusFiveArborHalvesMatch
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

theorem finish (M:Limit k 0 D z f A) (H:Feasible 3 (k+1) n z)
    (T:Tint 3 (k+1) 0 z f) (G:Balanced k A 1 f)
    (X:x<3^k) (C:f (put i x)=A):DeepAt 3 0 k D (child z i) x:=by
  cases k with
  | zero=>
    intro u U _ v V _ _ _
    have E:u=v:=by rw [pow_zero] at U V;omega
    rw [E,sub_self];exact dvd_zero _
  | succ k=>
    obtain ⟨y,Y,N⟩:=G.varies
    have V:=M.opened
    subst A
    exact (at_child (a:=0) H.lip i).mp (finish_levels (by decide)
      (H.raise_height (Nat.le_succ n)) T (put_lt i X) Y (Ne.symm N) V)

theorem base_child (M:Limit k 0 D z f A) (H:Feasible 3 (k+1) n z)
    (T:Tint 3 (k+1) 0 z f) (G:Balanced k A 1 f) (i:F):
    PartialPrefix 3 k D (child z i) (f ∘ put i) A:=by
  intro x X C y Y _
  have K:=finish M H T G (i:=i) X C _ X (Nat.ModEq.refl _) _ Y 0 (by decide) (by simp)
  rwa [zero_add] at K

theorem aligned (M:Limit k t D z f A) (H:Feasible 3 (k+t+1) n z)
    (T:Tint 3 (k+t+1) t z f) (G:Balanced k A (t+1) f)
    (V:Binary (k+t+1) f A B) (N:A≠B) (J:t<D):
    PartialPrefix 3 (k+t+1) D z f A:=by
  induction t generalizing n z f with
  | zero=>exact reunite M H.lip T G (base_child M H T G) J
  | succ t ih=>
    have h:=H.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    apply reunite M H.lip T G _ J
    intro i
    exact ih (M.down H T G V N i) (H.restrict i) (T.down H.lip i)
      (G.down i) (V.down i) (by omega)
end Torus.Pencil.Arbor.Depth.Halves
