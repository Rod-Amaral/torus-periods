import TorusFiveArborOrbitRayFlareCarry
namespace Torus.Duplex.Ridge.Flare
open Halo (stash stash_base price pays swap more combine single blocked frequency cadence cushion crosses window_sizes)
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}

variable {m k:ℕ} {z:ℤ} {T':Finset (Fin t)}

theorem total (F:Board q a (b+1) t) (G:Budget q R):
    (q-1)*(q*t)+R*(q^(b+1)-t)≤(q-1)*(2^a+(q+1)*(q^(b+1)-t)):=by
  have big:=G.big
  have H (x:ZMod 2):Trunk F x univ 0 0:=by
    constructor
    · intro i;simp [Int.ModEq]
    intro i _ u;simp [Int.ModEq]
  have C:=carry G (by decide:(0:ZMod 2)≠1) (H 0) (H 1) b (by omega)
  rw [card_univ,Fintype.card_fin] at C
  have B (x:ZMod 2):(stash F x univ).card≤2^a:=by
    simpa only [ZMod.card] using card_le_univ (stash F x univ)
  have V:=(H 0).fits (by omega) (by omega:0+b=b)
  rw [card_univ,Fintype.card_fin] at V
  unfold price at C
  generalize q^(b+1)=M at V C ⊢
  have W:M=M-t+t:=by omega
  rw [W] at C
  nlinarith only [C,Nat.mul_le_mul_left (q-1) (B 0),Nat.mul_le_mul_left (q-1) (B 1)]

end
end Torus.Duplex.Ridge.Flare
