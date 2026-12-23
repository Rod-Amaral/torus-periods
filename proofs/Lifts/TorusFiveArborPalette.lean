import TorusFiveArborLastUniversal
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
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

def varied (m:ℕ) (F:ℕ→ZMod 3→ZMod 3):Prop:=
  ∃x<3^m,∃y<3^m,∃i j,F x i≠F y j

theorem onlyHole (L:varied m F) (U:excludes m F A) (V:excludes m F B):A=B:=by
  obtain ⟨x,X,y,Y,i,j,N⟩:=L
  have E:∀a b u v:ZMod 3,¬(u≠v ∧ u≠a ∧ v≠a ∧ u≠b ∧ v≠b ∧ a≠b):=by decide
  exact Classical.byContradiction fun P=>E A B _ _ ⟨N,U x X i,U y Y j,V x X i,V y Y j,P⟩

theorem excludesMark (L:∀i:ZMod 3,varied m (branch F i)) (U:excludes (m+1) F A)
    (Q:marked m F I):False:=by
  obtain ⟨a,r,R,_,T⟩:=Q.line
  have E (i:ZMod 3) (N:i≠I):a+r*(i-I)=A:=
    onlyHole (L i) (T i N) (fun x X=>U _ (put_lt i X))
  have D:=E (I+1) (by simp)
  have V:=E (I+2) (by simpa using (by decide:(2:ZMod 3)≠0))
  apply R
  linear_combination V - D

theorem freeBranch (L:∀i:ZMod 3,varied m (branch F i)):
    ∃i:ZMod 3,¬marked m F i:=by
  by_contra! H
  obtain ⟨a,r,R,X,A⟩:=(H 0).line
  obtain ⟨b,s,S,_,B⟩:=(H 1).line
  obtain ⟨c,t,T,_,C⟩:=(H 2).line
  have K:=onlyHole (L 0) (B 0 (by decide)) (C 0 (by decide))
  have M:=onlyHole (L 1) (A 1 (by decide)) (C 1 (by decide))
  have N:=onlyHole (L 2) (A 2 (by decide)) (B 2 (by decide))
  have W:∀a b c r s t:ZMod 3,¬(r≠0 ∧ s≠0 ∧ t≠0 ∧
      b+s*(0-1)=c+t*(0-2) ∧ a+r*(1-0)=c+t*(1-2) ∧ a+r*(2-0)=b+s*(2-1) ∧
      a≠b+s*(0-1)):=by decide
  exact W a b c r s t ⟨R,S,T,K,M,N,fun D=>X (D.symm ▸ B 0 (by decide))⟩


def portion (a u:ℕ) (F:ℕ→ZMod 3→ZMod 3):ℕ→ZMod 3→ZMod 3:=
  fun x=>F (u+3^a*x)

noncomputable def flat (k a:ℕ) (F:ℕ→ZMod 3→ZMod 3):Finset ℕ:=
  (range (3^a)).filter fun u=>¬varied k (portion a u F)

theorem portion_put (a u:ℕ) (F:ℕ→ZMod 3→ZMod 3) (i:ZMod 3):
    portion (a+1) (put i u) F=portion a u (branch F i):=by
  funext x
  rw [portion,portion,branch,put,put,pow_succ]
  congr 1
  ring

theorem flat_sum (k a:ℕ) (F:ℕ→ZMod 3→ZMod 3):
    (flat k (a+1) F).card=∑i:ZMod 3,(flat k a (branch F i)).card:=by
  simp only [flat,card_filter]
  rw [sum_digits]
  simp only [portion_put]

theorem flat_full (V:¬varied (k+a) F):(flat k a F).card=3^a:=by
  have B (u:ℕ) (U:u<3^a) (x:ℕ) (X:x<3^k):u+3^a*x<3^(k+a):=spread_in U X
  have E:flat k a F=range (3^a):=by
    apply filter_true_of_mem
    intro u U
    have T:=B u (mem_range.mp U)
    rintro ⟨x,X,y,Y,i,j,N⟩
    exact V ⟨_,T x X,_,T y Y,i,j,N⟩
  rw [E,card_range]

theorem flat_le (k a:ℕ) (F:ℕ→ZMod 3→ZMod 3) (i:ZMod 3):
    (flat k a (branch F i)).card≤(flat k (a+1) F).card:=by
  rw [flat_sum]
  exact single_le_sum (f:=fun i=>(flat k a (branch F i)).card) (fun _ _=>Nat.zero_le _) (mem_univ i)

end Three

end Last

end Torus.Chain.Canopy
