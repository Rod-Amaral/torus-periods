import TorusFiveArborOrbitRayShed
namespace Torus.Duplex.Ridge.Peel
open Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]


theorem Single.slot (S:Single F x y P i) (d:ZMod q):∃j∈live F y P,tail F y j 0=d:=by
  have E:(series F y P).card=q:=by
    refine Eq.trans ?_ S.high
    exact card_image_of_injOn (fun _ hi _ hj e=>Weighted.unique (by have :=S.big;omega) hi hj e)
  have G:series F y P=univ:=eq_univ_of_card _ (by rw [ZMod.card,E])
  exact mem_image.mp (show d∈series F y P by rw [G];apply mem_univ)

theorem Single.protected (S:Single F x y P i) (u:ZMod q):F.S (i,x,u)∈pool F x P:=by
  apply pool_all
  intro l v V
  by_contra Z
  have W:¬F.Here l x b P.val:=fun h=>Z (present.mpr (h 0))
  have ne:i≠l:=fun e=>W (e ▸ S.here)
  have E:F.h (i,y,u) ≡ F.h (i,x,u) [ZMOD (q^b:ℕ)]:=(S.other u).trans (S.here u).symm
  have N:¬F.h (l,x,v) ≡ F.h (i,x,u) [ZMOD (q^b:ℕ)]:=fun e=>
    W (S.here.transfer (e.trans (S.here u)) (by have :=S.big;omega))
  have xy:=S.xy
  exact (F.ok (i,x,u) (i,y,u) (l,x,v) (by simp [xy]) (by simp [ne]) (by simp [ne])
    (Fair.turned V.symm) (chase E N)).1 rfl

theorem Single.trit (S:Single F x y P i) (E:F.S (i,x,u)=F.S (i,x,v)):
    tail F x i u=tail F x i v:=by
  by_contra N
  let c:=(v-u)/(tail F x i v-tail F x i u)
  let z:=u+(tail F y i 0-tail F x i u)*c
  have Y:Line q (q^(b+1+1)) (loc u (F.h (i,x,u))) (loc v (F.h (i,x,v)))
      (loc z (F.h (i,y,z))):=by
    apply Fair.ray (c:=c) ((S.here v).trans (S.here u).symm)
      ((S.other z).trans (S.here u).symm)
    · unfold c tail;unfold tail at N;field_simp [sub_ne_zero.mpr (Ne.symm N)]
    change z-u=(tail F y i z-tail F x i u)*c
    rw [S.calm S.mem z 0]
    exact add_sub_cancel_left _ _
  have uv:u≠v:=fun e=>N (by rw [e])
  have xy:=S.xy
  exact (F.ok (i,x,u) (i,x,v) (i,y,z) (by simp [uv]) (by simp [xy]) (by simp [xy])
    (Fair.twin E) Y).1 rfl

end
end Torus.Duplex.Ridge.Peel
