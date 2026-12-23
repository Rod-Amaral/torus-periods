import TorusFiveArborSumSparse
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b k t u v w q h r m n D:ℕ} [Fact p.Prime]
variable {X Y Z:Finset (ZMod p)} {f g l:ZMod p→ℕ}

/-- A weighted form of the three-set inequality. -/
theorem layers_cost (A:t≤X.card) (B:t≤Y.card) (C:Z.Nonempty)
    (Q:t+p+1≤X.card+Y.card+Z.card)
    (J:∀x∈X,∀y∈Y,∀z∈Z,x+y+z=0 → u≤f x+g y):
    t*u≤(∑x∈X,f x)+(∑y∈Y,g y):=by
  have P (i:ℕ) (I:i∈range u):t≤(X.filter fun x=>i<f x).card+
      (Y.filter fun y=>u-1-i<g y).card:=by
    let V:=X.filter fun x=>¬i<f x
    let W:=Y.filter fun y=>¬u-1-i<g y
    have D:(X.filter fun x=>i<f x).card+V.card=X.card:=
      card_filter_add_card_filter_not _
    have E:(Y.filter fun y=>u-1-i<g y).card+W.card=Y.card:=
      card_filter_add_card_filter_not _
    by_cases M:0<V.card
    · by_cases N:0<W.card
      · have K:V.card+W.card+Z.card≤p+1:=by
          apply sparse (card_pos.mp M) (card_pos.mp N) C
          intro x H y G z T L
          obtain ⟨U,R⟩:=mem_filter.mp H
          obtain ⟨F,S⟩:=mem_filter.mp G
          have:=J x U y F z T L
          have:=mem_range.mp I
          omega
        omega
      omega
    omega
  have K:=sum_le_sum P
  rw [sum_const,card_range,smul_eq_mul,mul_comm,sum_add_distrib,
      sum_range_reflect (fun i=>(Y.filter fun y=>i<g y).card)] at K
  exact K.trans (Nat.add_le_add (layers _ _ _) (layers _ _ _))

omit [Fact p.Prime] in
theorem trim (Z:Finset (ZMod p)) (l:ZMod p→ℕ) (H:0<h):
    Z.card<(Z.filter fun z=>l z≤(∑i∈Z,l i)/h).card+h:=by
  let s:=(∑i∈Z,l i)
  let W:=Z.filter fun z=>¬l z≤s/h
  have E:(Z.filter fun z=>l z≤s/h).card+W.card=Z.card:=
    card_filter_add_card_filter_not _
  have K:W.card*(s/h+1)≤s:=by
    have P (z:ZMod p) (L:z∈W):s/h+1≤l z:=Nat.succ_le_of_lt (not_le.mp (mem_filter.mp L).2)
    have U:=sum_le_sum P
    rw [sum_const,smul_eq_mul] at U
    exact U.trans (sum_le_sum_of_subset (filter_subset _ _))
  have D:W.card<h:=by
    by_contra! R
    have B:=(Nat.div_lt_iff_lt_mul H).mp (show s/h<s/h+1 by omega)
    rw [mul_comm] at K
    exact B.not_ge ((Nat.mul_le_mul_left _ R).trans K)
  rw [←E]
  exact Nat.add_lt_add_left D _

#print axioms layers_cost

end Torus.Compression.Sums
