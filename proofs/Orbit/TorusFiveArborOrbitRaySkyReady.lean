import TorusFiveArborOrbitRaySkyReserve
namespace Torus.Duplex.Sky
open Fill Finset Dusk
open scoped Classical
noncomputable section
variable {q k d n h:ℕ} [Fact q.Prime]
local notation "F" => ZMod q
variable {u v w:ZMod q}

def widthFor (k d:ℕ):ℕ:=k+(d+1)

def spareQty (k d:ℕ):ℕ:=2^(k+(d+1))-(2^(d+1)+k)

structure Ready (T:Tile q k d) (h:ℕ):Prop where
  size:T.H.card=h
  few:T.J.card≤h^2
  degree:Bound T.G univ h
  roots:Alone T.G T.H
  triangles:∃W:Finset (ZMod q),W.card≤2*h^3 ∧ ∀v∉W,Alone T.G (near T.G univ v)
  room:load h (spareQty k d)+h^2*(h+1)<q
  wide:2^(k+(d+1))≤q

variable {T:Tile q k d}

theorem Ready.team (L:Ready T h):Nonempty (Team T):=by
  obtain ⟨W,R,Y⟩:=L.triangles
  have E:load h (spareQty k d)+h^2*(h+1)<Fintype.card F:=by rw [ZMod.card];exact L.room
  obtain ⟨M,C,A,B⟩:=reserve_more L.degree L.size.le L.roots R Y L.few E
  refine ⟨⟨M,A,B,Fintype.equivOfCardEq ?_⟩⟩
  simp only [Fintype.card_coe,C,spare_count,spareQty]

theorem spare_add (k d:ℕ):spareQty k d+(2^(d+1)+k)=2^(k+(d+1)):=by
  apply Nat.sub_add_cancel
  have H:k+1≤2^k:=k.lt_two_pow_self
  have L:=Nat.le_mul_of_pos_right k (show 0<2^(d+1) by positivity)
  have J:=Nat.mul_le_mul_right (2^(d+1)) H
  rw [pow_add 2 k (d+1)]
  rw [add_mul,one_mul] at J
  omega

theorem Ready.scheme (L:Ready T h) (M:h+1=2^(d+1)+k+n):
    ∃S:Fill.Scheme q,S.hot.card+1=2^S.size+n ∧ 2^S.size≤q:=by
  obtain ⟨U⟩:=L.team
  refine ⟨U.plan.scheme,?_,L.wide⟩
  rw [U.count,L.size,spare_count]
  change h+spareQty k d+1=2^(k+(d+1))+n
  have E:=spare_add k d
  omega

end
end Torus.Duplex.Sky
