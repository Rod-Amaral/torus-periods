import TorusFiveArborOrbitRayWeighTicket
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]


theorem price_one (big:17≤q) (xy:x≠y) (A:Still F x P) (B:Still F y P)
    (I:i∈live F x P):1+(if tail F x i 0∈series F y P then q-1 else 0)
      ≤ (F.tokens x y i).card:=by
  split_ifs with h
  · obtain ⟨j,J,E⟩:=mem_image.mp h
    have X:=fixed_digit A I
    have Y:=fixed_digit B J
    have U:F.e (i,x)=F.e (j,y):=near (A i I).1 (B j J).1 E.symm
    have R:F.e (i,x)∈F.ports y:=Board.port_mem.mpr ⟨j,Y,U.symm⟩
    rw [Board.tokens,ite_eq_left (And.intro X R),
      Palette.all_values (P:=(i,x)) (Q:=(j,y)) big xy X Y U]
    omega
  rw [add_zero]
  apply card_pos.mpr
  unfold Board.tokens
  split
  · exact ⟨_,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
  exact ⟨_,mem_singleton_self _⟩

theorem price_common (big:17≤q) (xy:x≠y) (A:Still F x P) (B:Still F y P):
    (live F x P).card+(q-1)*(series F x P ∩ series F y P).card≤(pool F x P).card:=by
  let f:Fin t→ZMod q:=fun i=>tail F x i 0
  have I:Set.InjOn f (↑(live F x P)):=fun _ hi _ hj e=>unique (by omega) hi hj e
  have L:=sum_le_sum (s:=live F x P) (fun i J=>price_one big xy A B J)
  have S:=L.trans (ticket (by omega) xy)
  have H:∑i∈live F x P,(if tail F x i 0∈series F y P then q-1 else 0)
      = (q-1)*(series F x P ∩ series F y P).card:=by
    change ∑i∈live F x P,(if f i∈series F y P then q-1 else 0)
      = (q-1)*((live F x P).image f ∩ series F y P).card
    rw [←sum_image I (f:=fun u=>if u∈series F y P then q-1 else 0)]
    rw [sum_ite_mem _ _ (fun _=>q-1),sum_const,smul_eq_mul,mul_comm]
  simpa only [sum_add_distrib,H,sum_const,smul_eq_mul,mul_one] using S

end
end Torus.Duplex.Ridge.Weighted
