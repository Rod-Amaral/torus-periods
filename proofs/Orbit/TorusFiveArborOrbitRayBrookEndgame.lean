import TorusFiveArborOrbitRayBrookRatio
namespace Torus.Duplex.Ridge.Brook
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {B T:Finset (G q)}


variable {w:Pt q→Pt q}

theorem Grid.inj (Z:Grid B w c) (I:f∈stay B none) (J:g∈bunch B)
    {u v:G q} (U:u∈stay B none) (V:v∈bunch B)
    (E:act f (act g none)=act u (act v none)) (D:imageX g=imageX v):
    (f,g)=(u,v):=by
  have P:g=v:=Z.trans (mem_filter.mp J).1 (mem_filter.mp V).1 (by rw [finite_x J,finite_x V,D])
  subst v
  have N:imageX g≠0:=fun M=>(mem_filter.mp J).2.2 (by rw [finite_x J,M])
  rw [finite_x J,Z.scale I,Z.scale U,Option.some.injEq] at E
  have S:=mul_right_cancel₀ N E
  have A:f=u:=by
    apply Rivulet.ext
    rintro (_|x)
    · rw [(mem_filter.mp I).2,(mem_filter.mp U).2]
    rw [Z.scale I,Z.scale U,S]
  rw [A]

theorem Grid.count (Z:Grid B w c):
    (stay B none).card*(bunch B).card≤(q+1)*2:=by
  let V:=stay B none ×ˢ bunch B
  let f:=fun p:G q×G q=>act p.1 (act p.2 none)
  have D:V.card≤(univ:Finset (Pt q)).card*2:=by
    apply fibers _ _ f (fun _ _=>mem_univ _)
    intro p _
    let W:=V.filter (fun t=>f t=p)
    by_cases C:W.Nonempty
    · obtain ⟨⟨u,v⟩,J⟩:=C
      obtain ⟨M,E⟩:=mem_filter.mp J
      obtain ⟨U,A⟩:=mem_product.mp M
      let S:Finset F:={imageX v,1+c-imageX v}
      have K:S.card≤2:=(card_insert_le _ _).trans (by simp)
      refine le_trans (card_le_card_of_injOn (fun p:G q×G q=>imageX p.2) ?_ ?_) K
      · rintro ⟨f,g⟩ I
        obtain ⟨L,R⟩:=mem_filter.mp I
        obtain ⟨T,G⟩:=mem_product.mp L
        exact mem_insert.mpr ((Z.ratio T G U A (R.trans E.symm)).imp_right mem_singleton.mpr)
      rintro ⟨f,g⟩ I ⟨f',g'⟩ J H
      obtain ⟨L,R⟩:=mem_filter.mp I
      obtain ⟨T,G⟩:=mem_product.mp L
      obtain ⟨L',R'⟩:=mem_filter.mp J
      obtain ⟨T',G'⟩:=mem_product.mp L'
      exact Z.inj T G T' G' (R.trans R'.symm) H
    change W.card≤2
    rw [not_nonempty_iff_eq_empty.mp C,card_empty]
    omega
  simpa only [V,card_product,card_univ,Pt,Fintype.card_option,ZMod.card] using D

set_option exponentiation.threshold 650000 in
omit [Fact q.Prime] in
theorem no_grid (L:16≤K) (H:K^30000<q) (A:q≤K^43*m) (B:q≤K^43*(n+2))
    (C:m*n≤(q+1)*2):False:=by
  have D:8*K^43<q:=by
    apply lt_of_le_of_lt _ H
    refine le_trans (Nat.mul_le_mul_right _ (show 8≤K by omega)) ?_
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have E:q≤2*K^43*n:=by nlinarith
  have W:q≤8*(K^43*K^43):=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<q by omega)
    nlinarith only [Nat.mul_le_mul A E,Nat.mul_le_mul_left (2*(K^43)^2)
      (show m*n≤4*q by omega)]
  apply H.not_ge
  refine W.trans ((Nat.mul_le_mul_right _ (show 8≤K by omega)).trans ?_)
  rw [←pow_add,←pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem impossible (L:Strong B K):False:=by
  obtain ⟨A,H,w,R,I⟩:=standardized L
  obtain ⟨c,Z⟩:=grid R I
  exact no_grid H.big H.huge (H.stabilize none)
    ((H.stabilize (some 1)).trans (Nat.mul_le_mul_left _ Z.enough)) Z.count

end
end Torus.Duplex.Ridge.Brook
