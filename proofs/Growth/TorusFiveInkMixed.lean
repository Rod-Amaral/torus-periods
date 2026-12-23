import TorusFiveInkJump
namespace Torus.Duplex.Gem
open Digits Mix Ovals Finset
variable {a b d n t u v:ℕ}

open Ridge Extension
variable {p q:ℕ}

def price (q t b:ℕ) := t+(q-1)*(2*t-q^b)

theorem mixed (hq:q.Prime) (odd:2<q) (ht:2≤t) (hv:t≤q^b) (h:price q t b≤2^a) :
    Labels (2*q) (2^a*q^(b+1)) t := by
  let v:=2*t-q^b
  let u:=t-v
  have E:u+v=t:=by unfold u v;omega
  have D:u+v*q=price q t b:=by
    unfold price
    change u+v*q=t+(q-1)*v
    rw [show v*q=v+(q-1)*v by rw [←one_add_mul,show 1+(q-1)=q by omega,mul_comm],←add_assoc,E]
  have C:u*2+v≤q^b:=by unfold u v;omega
  have W:=binary (a:=a) (t:=u+v*q) (by rw [D];unfold price;omega) (D.le.trans h)
  have Y:=odd_labels hq odd (by omega:2≤u*2+v) C
  have g:=Mix.mix (u:=u) (v:=v) (clean (a:=a) (b:=b+1) hq odd) W Y
  rwa [E] at g

theorem at17 (hp:p.Prime) (hq:q.Prime) (big:17≤q) (large:12*q+4≤p)
    (hv:p+1≤q^b) (tight:2*(q^b-(p+1))<q-2) :
    Criterion q p b (price q (p+1) b) := by
  let _ : Fact q.Prime:=⟨hq⟩
  intro a
  rw [hit_iff hp hq (by omega) large]
  refine ⟨fun h=>?_,mixed hq (by omega) (by omega) hv⟩
  have G:=Palette.labels big (by omega) h
  have W:packLoss q b (p+1)=0:=Nat.div_eq_of_lt tight
  simpa only [price,meetFloor,W,Nat.sub_zero] using G

theorem all17 (hp:p.Prime) (hq:q.Prime) (big:17≤q) (large:12*q+4≤p)
    (level:Nat.clog q (p+1)=b) (tight:2*(q^b-(p+1))<q-2) (hn:0<n) (cn:p.Coprime n) :
    tau (2*q*p) (n*p)=2*q*(p+1) ↔
    2^Nat.clog 2 (price q (p+1) b)*q^(b+1)∣n ∨ 2^Nat.clog 2 (p+1)*q^(b+2)∣n :=
  heights hp hq (by omega) large level
    (at17 hp hq big large (by rw [←level];exact Nat.le_pow_clog hq.one_lt _) tight) hn cn

#print axioms mixed
#print axioms all17

end Torus.Duplex.Gem
