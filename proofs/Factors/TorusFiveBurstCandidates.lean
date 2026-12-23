import TorusFiveBurstJoin
namespace Torus.Distribution
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a b x y : ℕ} {S T:Finset ℕ}




variable {i j u v:ℕ}

noncomputable def candidates (i k N:ℕ) :=
  (smallFirst k N).filter (fun m=>∃r p:ℕ,p.Prime ∧ r<p ∧ m=r*p ∧ 4^(i-1)<r ∧ r≤4^i)

theorem big_unique (hp:p.Prime) (hq:q.Prime) (x:r<p) (y:t<q)
    (e:r*p=t*q) (a:0<r) (b:0<t) : r=t ∧ p=q := by
  have v:p=q:=by
    by_contra ne
    have d:p∣t*q:=e ▸ dvd_mul_left p r
    have f:q∣r*p:=e.symm ▸ dvd_mul_left q t
    have g:=hp.dvd_mul.mp d
    have h:=hq.dvd_mul.mp f
    have j:=Nat.le_of_dvd b (g.resolve_right (mt (Nat.prime_dvd_prime_iff_eq hp hq).mp ne))
    have l:=Nat.le_of_dvd a (h.resolve_right (mt (Nat.prime_dvd_prime_iff_eq hq hp).mp (Ne.symm ne)))
    omega
  subst q
  exact ⟨Nat.eq_of_mul_eq_mul_right hp.pos e,rfl⟩

theorem candidate_disjoint (lt:i<j) (k N:ℕ) : Disjoint (candidates i k N) (candidates j k N) := by
  apply disjoint_left.mpr
  intro m u v
  obtain ⟨_,r,p,hp,x,e,b,c⟩:=mem_filter.mp u
  obtain ⟨_,t,q,hq,y,g,f,_⟩:=mem_filter.mp v
  obtain ⟨rfl,_⟩:=big_unique hp hq x y (e.symm.trans g) (Nat.zero_le _ |>.trans_lt b) (Nat.zero_le _ |>.trans_lt f)
  exact (not_lt.mpr (c.trans (Nat.pow_le_pow_right (by decide:0<4) (by omega:i≤j-1)))) f

theorem candidate_many (pk:0<k) (hi:3 ≤ i) (wide:193*k*i≤n) (big:4^n≤N) :
    4^n ≤ 16*n*(candidates i k N).card := by
  have v:=Nat.mul_le_mul_right i pk
  have w:192*k*i+i≤n:=by nlinarith
  have hi':i≤n:=by omega
  have sub:192*k*i ≤ n-i:=by omega
  obtain ⟨S,u,f⟩:=early_interval hi
  obtain ⟨T,g,b⟩:=enough_primes (a:=n-i) (by nlinarith [show i≤k*i by simpa using v])
  let A:=S ×ˢ T
  have info {r p:ℕ} (h:(r,p)∈A) :
      1<r ∧ p.Prime ∧ r<p ∧ r*p∈candidates i k N := by
    obtain ⟨hr,hp⟩:=mem_product.mp h
    obtain ⟨lo,le,early⟩:=u _ hr
    obtain ⟨pr,lt,top⟩:=g _ hp
    have pow:r^(96*k)<p := by
      apply lt_of_le_of_lt _ lt
      apply (Nat.pow_le_pow_left le (96*k)).trans
      rw [show 4=2^2 by decide,←pow_mul,←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    have dist:r<p:=(Nat.le_pow (show 0<96*k by omega)).trans_lt pow
    have pos:1<r:=(Nat.one_le_pow _ _ (by decide:0<4)).trans_lt lo
    have lim:r*p≤N:=(Nat.mul_le_mul le top).trans (by rw [←pow_add,Nat.add_sub_of_le hi'];exact big)
    exact ⟨pos,pr,dist,mem_filter.mpr ⟨small_join pk pos pr early pow lim,r,p,pr,dist,rfl,lo,le⟩⟩
  have sz:A.card≤(candidates i k N).card:=by
    apply card_le_card_of_injOn (fun t=>t.1*t.2) (fun _ h=>(info h).2.2.2)
    intro x h y k eq
    obtain ⟨l,r,a,_⟩:=info h
    obtain ⟨u,v,c,_⟩:=info k
    exact Prod.ext_iff.mpr (big_unique r v a c eq (by omega) (by omega))
  rw [card_product] at sz
  calc
    _ = 4^i*4^(n-i) := by rw [←pow_add,Nat.add_sub_of_le hi']
    _ ≤ 2*S.card*(8*n*T.card) := Nat.mul_le_mul f (b.le.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (Nat.sub_le n i))))
    _ = 16*n*(S.card*T.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ sz

#print axioms candidate_many
end Torus.Distribution
