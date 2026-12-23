import TorusFiveSurgeRoom
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

theorem near_size (t16:16≤t) (sr:s≤r) (low:r≤2^t) :
    (32*r)^(32^(t/4+1)*(8*s*r))≤scaleTop t:=by
  have g : 32*r≤2^(5+t) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ low
  have room : 5+t≤2^t:= (by nlinarith only [t16,Nat.mul_le_mul_right t t16]:5+t≤t^2).trans
    (square t (by omega))
  apply (Nat.pow_le_pow_left g _).trans
  unfold scaleTop
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 2^t*(32^(t/4+1)*(8*2^t*2^t)):=
      Nat.mul_le_mul room (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (sr.trans low)) low))
    _ = 2^(t+(5*(t/4+1)+(3+t+t))):=by
      rw [show 32=2^5 by decide,show 8=2^3 by decide,←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add]
    _ ≤ 32^t:=by rw [show 32=2^5 by decide,←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)

theorem sharp (s2:2≤s) (tbig:64*(s+3)^2≤t) (ratio:2^(30*s)*t≤r)
    (size:(32*r)^(256*s*r)≤N) (lo:scaleTop t≤N) (hi:N≤scaleTop (t+1)) :
    Pinched N r s t:=by
  have w:t≤r:=(Nat.le_mul_of_pos_left _ (by positivity:0<2^(30*s))).trans ratio
  have q:16≤t ∧ s+2≤t:=by constructor <;> nlinarith only [tbig,s2,Nat.zero_le (s^2)]
  have rs:s+2≤r:=by omega
  rcases le_total r (2^t) with l|l
  · exact band s2 rs (by omega) (by omega) (near_room s2 ratio)
      ((near_size q.1 (by omega) l).trans lo) hi
  apply band s2 rs (by omega) (by omega) (far_room s2 tbig l) _ hi
  rw [show 32^1*(8*s*r)=256*s*r by ring]
  exact size

theorem rare_iff : m∈rareSet N r ↔ m≤N ∧ 1<m ∧ ∀P, SetPeriod m P → m^(r+2)<P:=by
  rw [rareSet,mem_filter,mem_upto]
  constructor
  · rintro ⟨⟨_,u⟩,hm,w⟩
    exact ⟨u,hm,fun P hp=>w.trans_le ((all_widths _ hm).1.2 hp)⟩
  rintro ⟨u,hm,w⟩
  exact ⟨⟨by omega,u⟩,hm,w _ (all_widths _ hm).1.1⟩

theorem rate_law (s2:2≤s) (tbig:64*(s+3)^2≤heightIndex N)
    (ratio:2^(30*s)*heightIndex N≤r) (size:(32*r)^(256*s*r)≤N)
    (hn:1<N) :
    r^((s-1)*r)*(rareSet N r).card^s ≤ heightIndex N^((s-1)*r)*N^s ∧
    heightIndex N^((s+3)*r)*N^s ≤ r^((s+3)*r)*(rareSet N r).card^s:=
  sharp s2 tbig ratio size (index_bounds hn).1 (index_bounds hn).2.le

#print axioms rate_law
#print axioms rare_iff

end Torus.Distribution.Surge
