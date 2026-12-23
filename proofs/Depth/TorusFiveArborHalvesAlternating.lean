import TorusFiveArborHalvesParity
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

def Alternating (m t:ℕ) (z:ℕ→ℤ):Prop:=
  ∀x<3^m,∀y<3^m,(3:ℤ)^(t+1)∣z y-z x ↔ x%2=y%2

theorem alternating_height (H:Feasible 3 (t+1) (2*(t+1)+c) z) (L:0<c)
    (P:Prefix 3 (t+1) t z) (V:Alternating (t+1) t z):
    t≤2*c:=by
  obtain ⟨f,T⟩:=P.tint
  have K (x y:ℕ) (X:x<3^(t+1)) (Y:y<3^(t+1)):f x=f y ↔ x%2=y%2:=
    (T.diff X Y).trans (V _ X _ Y)
  have Z:0<3^(t+1):=Nat.pow_pos (by decide)
  have J:1<3^(t+1):=one_lt_pow₀ (by decide) (by omega)
  have G:Balanced 0 (f 0) (t+1) f:=parity_balanced (u:=0) (fun x X=>K _ 0 X Z) (by decide)
  have W:Binary (t+1) f (f 0) (f 1):=by
    intro x X
    rw [K _ _ X Z,K _ _ X J]
    omega
  have N:f 0≠f 1:=fun R=>(by decide:¬(0%2=1%2)) ((K _ _ Z J).mp R)
  have E:0+t=t:=by omega
  apply height (k:=0) (t:=t) (c:=c) (by rwa [E]) (by omega)
    (by rw [E];exact T) G (by rw [E];exact W) N

theorem parity729 (H:Feasible 3 6 14 z)
    (P:Prefix 3 6 5 z) (V:Alternating 6 5 z):False:=by
  have :=alternating_height (t:=5) (c:=2) H (by decide) P V
  omega
end Torus.Pencil.Arbor.Depth.Halves
