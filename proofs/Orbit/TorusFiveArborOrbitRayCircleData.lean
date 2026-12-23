import TorusFiveArborOrbitRayCircleEven
namespace Torus.Duplex.Circle
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {n m k i j l a b:ℕ}

variable {q:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
local notation "L" => AlgebraicClosure (ZMod q)
local notation "emb" => algebraMap (ZMod q) (AlgebraicClosure (ZMod q))
variable {u v w t x y:ZMod q}


structure Data (q n:ℕ) [Fact q.Prime] where
  odd:2<q
  length:2*n=q+1
  frame:Frame n
  d:ZMod q
  ns:¬IsSquare d
  t:AlgebraicClosure (ZMod q)
  root:t^2=algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) d
  c:AlgebraicClosure (ZMod q)
  prim:IsPrimitiveRoot c (2*n)

theorem data (O:2<q) (E:2*n=q+1) (F:Frame n):Nonempty (Data q n):=by
  obtain ⟨d,N,_⟩:=Loom.twins O
  obtain ⟨t,T⟩:=IsAlgClosed.exists_pow_nat_eq (emb d) (by decide:0<2)
  have C:((2*n:ℕ):L)=1:=by rw [E,Nat.cast_succ,CharP.cast_eq_zero,zero_add]
  let _ : NeZero ((2*n:ℕ):L):=⟨by rw [C];exact one_ne_zero⟩
  obtain ⟨c,P⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (2*n)
  exact ⟨⟨O,E,F,d,N,t,T,c,P⟩⟩

variable (R:Data q n)
include R in
theorem Data.pos:0<n:=by have :=R.frame.large;omega

theorem Data.d_ne:R.d≠0:=fun E=>R.ns (by rw [E];exact IsSquare.zero)

theorem Data.t_ne:R.t≠0:=by
  intro E
  have H:=R.root
  rw [E] at H
  exact (map_ne_zero emb).mpr R.d_ne (H.symm.trans (by simp))

include R in
theorem Data.two_ne:(2:L)≠0:=by
  have H:=((map_ne_zero emb).mpr (Reflection.twice_nonzero R.odd))
  simpa only [map_ofNat] using H

theorem Data.den (x:K):emb x-R.t≠0:=by
  intro G
  have H:emb (x^2)=emb R.d:=by rw [map_pow,sub_eq_zero.mp G,R.root]
  exact Loom.difference R.ns (sub_eq_zero.mpr ((emb).injective H))

theorem Data.frobenius:R.t^q= -R.t:=by
  obtain ⟨k,E⟩:=(Fact.out:q.Prime).odd_of_ne_two (by have :=R.odd;omega)
  conv_lhs=>arg 2;rw [show q=2*(q/2)+1 by omega]
  rw [pow_succ,pow_mul,R.root,←map_pow,Loom.minus R.odd R.ns,map_neg,map_one,neg_one_mul]

end
end Torus.Duplex.Circle
