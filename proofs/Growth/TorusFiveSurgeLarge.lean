import TorusFiveSurgeCount
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

theorem large_period (hm:0<m) (pr:p.Prime) (far:16*m<p)
    (room:m^s<p) (spos:0<s) (freq:r+2+s*r≤s*m.primeFactors.card) :
    (m*p)^(r+2)<exactFormula (m*p):=by
  have rate := (Extension.growth_all hm pr (by omega)).1
  apply (Nat.pow_lt_pow_iff_left (spos.ne')).mp
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left rate s)
  rw [←pow_mul,mul_comm (r+2) s,pow_mul,mul_pow]
  calc
    _ < (p*p^s)^(r+2):=Nat.pow_lt_pow_left
      (Nat.mul_lt_mul_of_pos_right room (Nat.pow_pos pr.pos)) (by omega)
    _ = p^((s+1)*(r+2)):=by rw [pow_mul,pow_succ' p s]
    _ ≤ _:=by
      rw [←pow_mul]
      apply Nat.pow_le_pow_right pr.pos
      nlinarith only [freq]

theorem include_tray (sy:16≤Y^h) (hs:2≤s)
    (freq:r+2+s*r≤s*h) (S:Finset ℕ) (N:ℕ) :
    tray Y ((Y^h)^s) h S N ⊆ rareSet N r:=by
  intro n hn
  obtain ⟨⟨pos,lim⟩,m,p,e,pp,lt,hm,hi,_,card⟩:=mem_tray hn
  subst n
  have far:16*m<p:=by
    apply lt_of_le_of_lt _ lt
    apply le_trans _ (Nat.pow_le_pow_right (by omega:0<Y^h) hs)
    rw [sq]
    exact Nat.mul_le_mul sy hi
  refine mem_filter.mpr ⟨mem_upto.mpr ⟨pos,lim⟩,pp.one_lt.trans_le (Nat.le_mul_of_pos_left _ hm),?_⟩
  exact large_period hm pp far ((Nat.pow_le_pow_left hi _).trans_lt lt)
    (by omega:0<s) (by rwa [card])

theorem lower_raw (ph:0<h) (pu:0<u) (hs:2≤s)
    (freq:r+2+s*r≤s*h) (eq:Y=(16*h)^(32^u))
    (size:4*((Y^h)^s)^2*Y^h≤N) (le:N≤scaleTop (t+1)) :
    u^h*N ≤ 16^h*h.factorial*32^(t+2)*(rareSet N r).card:=by
  have y:16≤Y:=by rw [eq];exact (show 16≤16*h by omega).trans (Nat.le_pow (by positivity))
  have a:Y≤Y^h:=Nat.le_pow ph
  have b:Y^h≤(Y^h)^s:=Nat.le_pow (by omega)
  have c:32≤(Y^h)^s:=(show 32≤16^2 by decide).trans
    ((Nat.pow_le_pow_left (y.trans a) 2).trans (Nat.pow_le_pow_right (by omega) hs))
  obtain ⟨S,stocked⟩:=stock ph pu eq
  have lower:=supply_count ph stocked (a.trans b) c size le
  exact lower.trans (Nat.mul_le_mul_left _ (card_le_card (include_tray (y.trans a) hs freq S N)))

#print axioms lower_raw

end Torus.Distribution.Surge
