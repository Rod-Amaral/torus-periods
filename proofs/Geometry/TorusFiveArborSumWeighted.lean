import TorusFiveArborSumBalance
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b k t u v w q h r m n D:ℕ} [Fact p.Prime]
variable {X Y Z:Finset (ZMod p)} {f g l:ZMod p→ℕ}

theorem Cost.total (J:Cost X Y Z f g l m u) (M:p*u≤m)
    (A:X.Nonempty) (B:Y.Nonempty) (C:Z.Nonempty)
    (P:∀x∈X,f x≤m) (Q:∀y∈Y,g y≤m) (R:∀z∈Z,l z≤m):
    (X.card+Y.card+Z.card)*m≤(p+1)*m+(∑x∈X,f x)+(∑y∈Y,g y)+(∑z∈Z,l z):=by
  by_cases T:X.card+Y.card+Z.card≤p+1
  · have:=Nat.mul_le_mul_right m T
    omega
  by_cases U:Z.card+p≤X.card+Y.card
  · exact J.small M C R U
  by_cases V:X.card+p≤Y.card+Z.card
  · have:=J.turn.small M A P V
    rw [show Y.card+Z.card+X.card=X.card+Y.card+Z.card by omega] at this
    omega
  by_cases W:Y.card+p≤Z.card+X.card
  · have:=J.turn.turn.small M B Q W
    rw [show Z.card+X.card+Y.card=X.card+Y.card+Z.card by omega] at this
    omega
  exact J.balanced M (by omega) (by omega) (by omega) (by omega)

def occupied (f:ZMod p→ℕ):Finset (ZMod p):=univ.filter fun x=>0<f x

theorem present {i:ZMod p}:i∈occupied f ↔ 0<f i:=by simp [occupied]

theorem spent (P:∀x,f x≤m):
    (∑x,f x)+(∑x∈occupied f,(m-f x))=(occupied f).card*m:=by
  have E:(∑x,f x)=∑x∈occupied f,f x:=by
    apply (sum_subset (subset_univ _) ?_).symm
    intro x _ K
    exact Nat.eq_zero_of_not_pos (mt present.mpr K)
  rw [E,←sum_add_distrib]
  simp only [Nat.add_sub_of_le (P _),sum_const,smul_eq_mul]

theorem weighted (M:p*u≤m)
    (A:∃x,0<f x) (B:∃y,0<g y) (C:∃z,0<l z)
    (P:∀x,f x≤m) (Q:∀y,g y≤m) (R:∀z,l z≤m)
    (L:∀x y z,0<f x → 0<g y → 0<l z → x+y+z=0 → f x+g y+l z≤m+u):
    (∑x,f x)+(∑y,g y)+(∑z,l z)≤(p+1)*m:=by
  have J:Cost (occupied f) (occupied g) (occupied l)
      (fun x=>m-f x) (fun y=>m-g y) (fun z=>m-l z) m u:=by
    intro x H y I z K E
    have:=L _ _ _ (present.mp H) (present.mp I) (present.mp K) E
    dsimp only
    omega
  have G:=J.total M (by simpa only [Finset.Nonempty,present] using A)
    (by simpa only [Finset.Nonempty,present] using B) (by simpa only [Finset.Nonempty,present] using C)
    (fun _ _=>Nat.sub_le _ _) (fun _ _=>Nat.sub_le _ _) (fun _ _=>Nat.sub_le _ _)
  rw [add_mul,add_mul] at G
  have S:=spent P
  have T:=spent Q
  have V:=spent R
  omega

#print axioms weighted

end Torus.Compression.Sums
