import TorusFiveJointBoard
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}

def channel (p n r s w:ℕ) (X Y Z:ℤ) :=
  Flat (↑p) ((p:ℤ)^n) (r,X) (s,Y) (w,Z)

variable {s w x y z:ℕ} {X Y Z:ℤ}

theorem bit_push (hr:r<p) (hs:s<p)
    (H:channel p (n+1) r s w (↑(x%2)+(p:ℤ)*X) (↑(y%2)+(p:ℤ)*Y) (↑(z%2)+(p:ℤ)*Z))
    (rule:r=s → z=x ∨ z=y) (e:x%2=y%2) : x%2=z%2 := by
  by_contra v
  have dv := take_digit (r:=r) (s:=s) (w:=w) (u:=↑(x%2)) (v:=↑(y%2)) (q:=↑(z%2))
    (X:=X) (Y:=Y) (Z:=Z) H
  rw [area,e,sub_self,zero_mul,sub_zero] at dv
  have d : (p:ℤ)∣(s:ℤ)-r := by
    rcases (show (↑(z%2):ℤ)-↑(y%2)=1 ∨ (↑(z%2):ℤ)-↑(y%2)= -1 by omega) with u|u <;>
      rw [u] at dv <;> simpa only [mul_neg_one,mul_one,dvd_neg] using dv
  have same := (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr d)).eq_of_lt_of_lt hr hs
  rcases rule same with u|u <;> omega

theorem read_binary (hr:r<p) (hs:s<p) (hw:w<p)
    (hx:x<2^t) (hy:y<2^t) (hz:z<2^t)
    (a:r=s → z=x ∨ z=y) (b:s=w → x=y ∨ x=z) (c:w=r → y=z ∨ y=x)
    (H:channel p (t+n) r s w (expand p x X t) (expand p y Y t) (expand p z Z t)) :
    x=y ∧ x=z ∧ channel p n r s w X Y Z := by
  induction t generalizing x y z with
  | zero =>
    simp only [pow_zero] at hx hy hz
    exact ⟨by omega,by omega,by simpa only [expand,zero_add] using H⟩
  | succ t ih =>
    rw [show t+1+n=t+n+1 by omega,expand,expand,expand] at H
    have d := bit_push hr hs H a
    have e := bit_push hs hw (n:=t+n) (x:=y) (y:=z) (z:=x) (w:=r) (Flat.rotate H) b
    have g := bit_push hw hr (n:=t+n) (x:=z) (y:=x) (z:=y) (w:=s) (Flat.rotate (Flat.rotate H)) c
    have xy : x%2=y%2 := by omega
    have xz := d xy
    have rest : channel p (t+n) r s w (expand p (x/2) X t) (expand p (y/2) Y t)
        (expand p (z/2) Z t) := by
      exact strip_digit (p:=p) (n:=t+n) (r:=r) (s:=s) (w:=w)
        (u:=↑(x%2)) (v:=↑(y%2)) (q:=↑(z%2)) (Nat.zero_le _ |>.trans_lt hr) H
        (by rw [xy]) (by rw [xz])
    rw [pow_succ] at hx hy hz
    obtain ⟨m,l,r⟩ := ih (x:=x/2) (y:=y/2) (z:=z/2) (by omega) (by omega) (by omega)
      (by intro h;rcases a h with u|u <;> omega) (by intro h;rcases b h with u|u <;> omega)
      (by intro h;rcases c h with u|u <;> omega) rest
    exact ⟨by omega,by omega,r⟩

#print axioms read_binary
end Torus.PairCode
