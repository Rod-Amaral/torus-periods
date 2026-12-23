import TorusFiveArborLastBranch
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

namespace Three
variable {F:ℕ→ZMod 3→ZMod 3} {A B C I J:ZMod 3}

theorem one_omission (L:live m F) (U:excludes m F A) (V:excludes m F B):A=B:=by
  obtain ⟨x,X,i,j,N⟩:=L
  have E:∀a b u v:ZMod 3,¬(u≠v ∧ u≠a ∧ v≠a ∧ u≠b ∧ v≠b ∧ a≠b):=by decide
  exact Classical.byContradiction fun P=>E A B _ _ ⟨N,U x X i,U x X j,V x X i,V x X j,P⟩

theorem reduce (L:∀i:ZMod 3,live m (branch F i)) (U:excludes (m+1) F A)
    (Q:marked m F I):False:=by
  obtain ⟨a,r,R,_,T⟩:=Q.line
  have E (i:ZMod 3) (N:i≠I):a+r*(i-I)=A:=
    one_omission (L i) (T i N) (fun x X=>U _ (put_lt i X))
  have D:=E (I+1) (by simp)
  have V:=E (I+2) (by simpa using (by decide:(2:ZMod 3)≠0))
  apply R
  linear_combination V - D

theorem unmarked (L:∀i:ZMod 3,live m (branch F i)):
    ∃i:ZMod 3,¬marked m F i:=by
  by_contra! H
  obtain ⟨a,r,R,X,A⟩:=(H 0).line
  obtain ⟨b,s,S,_,B⟩:=(H 1).line
  obtain ⟨c,t,T,_,C⟩:=(H 2).line
  have K:=one_omission (L 0) (B 0 (by decide)) (C 0 (by decide))
  have M:=one_omission (L 1) (A 1 (by decide)) (C 1 (by decide))
  have N:=one_omission (L 2) (A 2 (by decide)) (B 2 (by decide))
  have W:∀a b c r s t:ZMod 3,¬(r≠0 ∧ s≠0 ∧ t≠0 ∧
      b+s*(0-1)=c+t*(0-2) ∧ a+r*(1-0)=c+t*(1-2) ∧ a+r*(2-0)=b+s*(2-1) ∧
      a≠b+s*(0-1)):=by decide
  exact W a b c r s t ⟨R,S,T,K,M,N,fun D=>X (D.symm ▸ B 0 (by decide))⟩

end Three

end Last

end Torus.Chain.Canopy
