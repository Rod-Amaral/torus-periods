import TorusFiveArborSixthPass
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Sixth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

open Fifth

theorem twoFuture (li:l≠i) (mi:m≠i) (ml:m≠l) (z:ℕ→ℤ) (x:ℕ):
    (∑y∈range (3^3),future 2 z i l x y 3)+(∑y∈range (3^3),future 2 z i m x y 3)
      ≤laterSum 2 3 3 z i x:=by
  unfold future laterSum cross
  rw [sum_comm (s:=range (3^3)),sum_comm (s:=range (3^3)),←sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [three i l m li.symm mi.symm ml.symm,sum_insert (by simp [li.symm,mi.symm]),
    sum_insert (by simp [ml.symm]),sum_singleton]
  exact Nat.le_add_left _ _

theorem twoNine (li:l≠i) (ut:u≠t) (P:∀v:T,v=t ∨ v=u → ∀y<3^2,
    z (put i x)≡z (pt3 l v y) [ZMOD (3:ℤ)^3]):
    18≤∑y∈range (3^3),future 2 z i l x y 3:=by
  rw [sum_digits 3 2]
  apply le_trans _ (sum_le_sum_of_subset (subset_univ ({t,u}:Finset T)))
  have F:18=∑_∈({t,u}:Finset T),∑_∈range (3^2),(1:ℕ):=by simp [Ne.symm ut]
  rw [F]
  apply sum_le_sum
  intro v hv
  rw [mem_insert,mem_singleton] at hv
  apply sum_le_sum
  intro y hy
  exact future_pos li (P v hv _ (mem_range.mp hy))

theorem Sheet.impossible (D:Sheet z p i r) (G:Sheet z p l r) (li:l≠i):False:=by
  obtain ⟨c,X⟩:=D.heavy
  obtain ⟨y,hy,L⟩:=D.matches G li X
  obtain ⟨m,_,_,M,_⟩:=D.six G li X 0
  obtain ⟨x,hx,U⟩:=D.budget 0 m
  have E:=L 0 m M x hx
  have V:1≤laterSum 2 4 5 z i (pt3 0 m x):=by
    apply le_trans _ (future_sum 2 z i l 4 5 _)
    apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_range.mpr hy))
    exact future_pos li (E.of_dvd (pow_dvd_pow _ (by decide:5≤6)))
  have P (k:T) (N:k≠0):18≤∑t∈range (3^3),future 2 (trim 4 z i) 0 k (put m x) t 3:=by
    obtain ⟨a,b,B,A,C⟩:=D.six G li X k
    apply twoNine N B
    intro v e w hw
    have H:labels z p i r k v=c:=by rcases e with rfl|rfl <;> assumption
    have R:=E.trans (L k v H w hw).symm
    rw [Int.modEq_iff_dvd,pt3,pt3,D.diff (put_lt 0 (put_lt m hx)) (put_lt k (put_lt v hw)),
      show (3:ℤ)^6=3^3*3^3 by decide] at R
    exact Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left (by decide:(3:ℤ)^3≠0)).mp R)
  have W:=(Nat.add_le_add (P 1 (by decide)) (P 2 (by decide))).trans
    (twoFuture (by decide) (by decide) (by decide) _ _)
  omega

#print axioms Sheet.impossible

end Sixth

end Torus.Pencil.Trio.Reach
