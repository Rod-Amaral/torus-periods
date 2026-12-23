import TorusFiveArborOrbitRayCircleArc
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

variable (R:Data q n)


include R in
theorem Data.scheme:∃S:Loom.Scheme q,S.hot.card=3:=by
  obtain ⟨A,B,_⟩:=R.frame.shape R.frame.a (.inl rfl)
  obtain ⟨C,D,_⟩:=R.frame.shape R.frame.b (.inr rfl)
  obtain ⟨x,X⟩:=R.coord_surj A B
  obtain ⟨y,Y⟩:=R.coord_surj C D
  have P:R.live x:=.inl X
  have Q:R.live y:=.inr Y
  have J:x≠y:=by
    intro E
    exact R.frame.distinct (X.symm.trans ((congrArg R.coord E).trans Y))
  have LL (u:K) (U:u∈({0,x,y}:Finset K)):u=0 ∨ R.live u:=by
    simp only [mem_insert,mem_singleton] at U
    rcases U with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr P
    · exact .inr Q
  refine ⟨⟨R.odd,{0,x,y},R.tip,R.colour,?_,?_,?_,?_⟩,?_⟩
  · exact fun u U=>R.colour_one (LL u U)
  · exact fun u U v V E=>R.avoid (LL u U) (LL v V) E
  · exact fun u U v V E w W F G=>R.cap (LL u U) (LL v V) (LL w W) E F G
  · exact fun u U _ _ E=>R.chord (LL u U) E
  change ({0,x,y}:Finset K).card=3
  simp [J,Ne.symm (R.live_ne P),Ne.symm (R.live_ne Q)]

theorem three (O:5≤q) (H:∀e:ℕ,q+1≠2^e):
    ∃S:Loom.Scheme q,S.hot.card=3:=by
  obtain ⟨k,E⟩:=(Fact.out:q.Prime).odd_of_ne_two (by omega)
  obtain ⟨F⟩:=exists_frame (by omega:3≤k+1) (by rwa [show 2*(k+1)=q+1 by omega])
  obtain ⟨R⟩:=data (by omega:2<q) (by omega) F
  exact R.scheme

end
end Torus.Duplex.Circle
