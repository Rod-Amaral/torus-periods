import TorusFiveArborOrbitRayDriftCarry
namespace Torus.Duplex.Ridge.Drift
open Halo (price)
open Crest
open Halo (stash stash_block stash_base stash_disjoint stash_mono stash_old stash_piece Incidence flip match_three)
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


theorem average_bound (F:Board q a (b+1) t) (x:ZMod 2):fee F x univ≤q*2^a:=by
  trans (univ:Finset (ZMod q)).card • (2^a:ℕ)
  · apply sum_le_card_nsmul
    intro u _
    simpa only [ZMod.card] using card_le_univ (stash (rot F u) x univ)
  rw [card_univ,ZMod.card,smul_eq_mul]

theorem total (F:Board q a (b+1) t) (G:Rate q R):
    (q-1)*(q*t)+R*(q^(b+1)-t)≤(q-1)*(2^a+(q+1)*(q^(b+1)-t)):=by
  have big:=G.old
  have H (x:ZMod 2):Trunk F x univ 0 0:=by
    constructor
    · intro i;simp [Int.ModEq]
    intro i _ u;simp [Int.ModEq]
  obtain ⟨p,L,C⟩:=carry G (by decide:(0:ZMod 2)≠1) (H 0) (H 1) b (by omega)
  rw [card_univ,Fintype.card_fin] at C
  have J:p≤2^a+2^a:=by
    apply Nat.le_of_mul_le_mul_left _ (by omega:0<q)
    rw [mul_add]
    exact L.trans (Nat.add_le_add (average_bound F 0) (average_bound F 1))
  have V:=(H 0).fits (by omega) (by omega:0+b=b)
  rw [card_univ,Fintype.card_fin] at V
  unfold price at C
  generalize q^(b+1)=M at V C ⊢
  have W:M=M-t+t:=by omega
  rw [W] at C
  nlinarith only [C,Nat.mul_le_mul_left (q-1) J]

end
end Torus.Duplex.Ridge.Drift
