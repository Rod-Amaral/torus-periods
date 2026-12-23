import TorusFiveTailLaw
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

noncomputable def tray (Y P k:ℕ) (S:Finset ℕ) (X:ℕ) :=
  (upto X).filter (fun n=> ∃m p:ℕ, n=m*p ∧ p.Prime ∧ P<p ∧ 0<m ∧ m≤Y^k ∧
    m.primeFactors⊆S ∧ m.primeFactors.card=k)

theorem mem_tray (h:n∈tray Y P k S X) :
    (0<n ∧ n≤X) ∧ ∃m p:ℕ, n=m*p ∧ p.Prime ∧ P<p ∧ 0<m ∧ m≤Y^k ∧
    m.primeFactors⊆S ∧ m.primeFactors.card=k :=
  ⟨mem_upto.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem weight (sy:∀q∈S,q.Prime ∧ q≤Y) (yp:Y≤P) (m:n∈tray Y P k S X) :
    score S n=k:=by
  obtain ⟨_,c,p,rfl,pr,gt,hc,_,sub,card⟩:=mem_tray m
  have eq:S.filter (·∣c*p)=c.primeFactors:=by
    ext q
    constructor
    · intro w
      obtain ⟨w,d⟩:=mem_filter.mp w
      obtain ⟨prime,g⟩:=sy q w
      have dv: q∣c := (prime.dvd_mul.mp d).resolve_right (fun v=>by
        have e:=(Nat.prime_dvd_prime_iff_eq prime pr).mp v
        omega)
      exact Nat.mem_primeFactors.mpr ⟨prime,dv,hc.ne'⟩
    exact fun w=>mem_filter.mpr ⟨sub w,dvd_mul_of_dvd_left (Nat.mem_primeFactors.mp w).2.1 _⟩
  rw [score,eq,card]

theorem extend (pr:q.Prime) (hq:q∈S) (le:q≤Y) (w:n∈tray Y P k (S.erase q) (X/q)) :
    n*q ∈ tray Y P (k+1) S X:=by
  obtain ⟨⟨pos,lim⟩,m,p,e,pp,lt,hm,hi,sub,card⟩:=mem_tray w
  have eq : (m*q).primeFactors=insert q m.primeFactors:=by
    rw [Nat.primeFactors_mul hm.ne' pr.ne_zero,pr.primeFactors,union_comm,singleton_union]
  have no:q∉m.primeFactors:=fun z=>(mem_erase.mp (sub z)).1 rfl
  refine mem_filter.mpr ⟨mem_upto.mpr ⟨Nat.mul_pos pos pr.pos,(Nat.le_div_iff_mul_le pr.pos).mp lim⟩,
    m*q,p,by rw [e,mul_right_comm],pp,lt,Nat.mul_pos hm pr.pos,
    by rw [pow_succ];exact Nat.mul_le_mul hi le,?_,?_⟩
  · rw [eq]
    exact insert_subset hq (sub.trans (erase_subset _ _))
  rw [eq,card_insert_of_notMem no,card]

end Torus.Distribution.Surge
