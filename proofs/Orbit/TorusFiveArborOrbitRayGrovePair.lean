import TorusFiveArborOrbitRayGrove
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}


theorem bin_pair (W:0<w) (L:1<l) (Q:0<q) (I:i≤j)
    (E:bin w l (q^i)=bin w l (q^j)):
    ∃b:ℕ,close w (q^(j-i)) (l^b):=by
  have B:=bin_order W L (Nat.pow_pos Q) E
  have C:=bin_order W L (Nat.pow_pos Q) E.symm
  have J:Nat.log l (q^i)≤Nat.log l (q^j):=Nat.log_mono_right (Nat.pow_le_pow_right Q I)
  obtain ⟨b,V⟩:=Nat.exists_eq_add_of_le J
  rw [V,pow_add] at B C
  have Y:q^j=q^i*q^(j-i):=by rw [←pow_add,Nat.add_sub_of_le I]
  have D:0<q^i*l^Nat.log l (q^i):=by positivity
  refine ⟨b,?_⟩
  rw [Y] at B C
  constructor
  · apply Nat.le_of_mul_le_mul_left _ D
    nlinarith only [C]
  apply Nat.le_of_mul_le_mul_left _ D
  nlinarith only [B]

theorem matching (R:0<r) (W:0<w) (Q:0<q) (N:ℕ):
    ∃k:ℕ,N<k ∧ aligned r w (q^k):=by
  let f:ℕ→{l:ℕ // l∈r.primeFactors}→Fin (w*r):=fun i l=>
    ⟨bin w l (q^(i*(N+1))),by
      obtain ⟨L,D,_⟩:=Nat.mem_primeFactors.mp l.property
      exact (bin_bounds L.one_lt (Nat.pow_pos Q) W).2.trans_le (Nat.mul_le_mul_left w (Nat.le_of_dvd R D))⟩
  obtain ⟨i,j,I,E⟩:=Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨u,v,G,V⟩:∃u v:ℕ,u<v ∧ f u=f v:=by
    rcases lt_or_gt_of_ne I with h|h
    · exact ⟨i,j,h,E⟩
    exact ⟨j,i,h,E.symm⟩
  have B:=Nat.mul_le_mul_right (N+1) (show u+1≤v from G)
  rw [add_mul,one_mul] at B
  refine ⟨v*(N+1)-u*(N+1),by omega,fun l H=>?_⟩
  have Z:bin w l (q^(u*(N+1)))=bin w l (q^(v*(N+1))):=congrArg Fin.val (congrFun V ⟨l,H⟩)
  exact bin_pair W (Nat.mem_primeFactors.mp H).1.one_lt Q (by omega) Z
end Torus.High
