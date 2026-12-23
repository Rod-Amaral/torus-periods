import TorusFiveSurgeAbsorb
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

theorem length (s2:2≤s) (rs:s+2≤r) :
    ∃ h:ℕ,0<h ∧ h≤2*r ∧ r+2+s*r≤s*h ∧ s*h≤(s+2)*r:=by
  let c:=(r+2)/s
  have e:s*c≤r+2:=Nat.mul_div_le _ _
  have f:r+2<s*c+s:=by
    rw [mul_comm s c]
    exact Nat.lt_div_mul_add (a:=r+2) (by omega)
  have g:=Nat.mul_le_mul_right c s2
  refine ⟨r+c+1,by omega,by omega,?_,?_⟩ <;> simp only [mul_add,mul_one,add_mul] <;> omega

theorem fits (s2:2≤s) (big:s+2≤r) (ch:h≤2*r) (Yeq:Y=(16*h)^(32^u))
    (size:(32*r)^(32^u*(8*s*r))≤N) :
    4*((Y^h)^s)^2*Y^h≤N:=by
  let Z:=(32*r)^(32^u)
  have yb : Y≤Z:=by rw [Yeq];exact Nat.pow_le_pow_left (by omega) _
  have zz : 4≤Z := (show 4≤32*r by omega).trans (Nat.le_pow (by positivity))
  rw [pow_mul (32*r) (32^u)] at size
  apply le_trans _ size
  calc
    _ ≤ Z*((Z^h)^s)^2*Z^h:=
      Nat.mul_le_mul (Nat.mul_le_mul zz (Nat.pow_le_pow_left
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left yb h) s) 2)) (Nat.pow_le_pow_left yb h)
    _ = Z^(1+h*s*2+h):=by rw [pow_add,pow_add,pow_one,pow_mul Z _ 2,pow_mul Z h s]
    _ ≤ Z^(8*s*r):=by
      apply Nat.pow_le_pow_right (by omega:0<Z)
      nlinarith only [Nat.mul_le_mul_right s ch,Nat.mul_le_mul_right r s2,ch,big,s2]

def Pinched (N r s t:ℕ) : Prop :=
  r^((s-1)*r)*(rareSet N r).card^s ≤ t^((s-1)*r)*N^s ∧
  t^((s+3)*r)*N^s ≤ r^((s+3)*r)*(rareSet N r).card^s

theorem band (s2:2≤s) (big:s+2≤r) (up:0<u) (ut:u≤t)
    (room:(2^25)^s*t^(s+3)≤r*u^(s+2))
    (size:(32*r)^(32^u*(8*s*r))≤N) (le:N≤scaleTop (t+1)) :
    Pinched N r s t:=by
  have sm : 1024^s*t≤r:=by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos up (n:=s+2))
    apply le_trans _ room
    rw [mul_assoc,pow_succ t (s+2)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) s) (by
      rw [mul_comm];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ut _))
  have tr:t≤r:=(Nat.le_mul_of_pos_left _ (by positivity:0<1024^s)).trans sm
  refine ⟨end_upper (by omega) sm (upper_raw (by omega) le _) (by omega),?_⟩
  obtain ⟨h,pos,ch,freq,cost⟩:=length s2 big
  have lo:=lower_raw pos up s2 freq rfl (fits s2 big ch rfl size) le
  exact end_lower up (ut.trans tr) room cost
    (lo.trans (Nat.mul_le_mul_right _ (coarse tr (by omega) ch)))

#print axioms band

end Torus.Distribution.Surge
