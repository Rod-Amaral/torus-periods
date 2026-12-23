import TorusFiveWarpDesign
namespace Torus.Refine.Warp
open Digits Interleave
variable {a b d m n k p q t j r l x y z:ℕ} {u v w:ℤ}

def span (r:ℕ) := tri (r-1)+2^Nat.clog 2 r
def time (r:ℕ) := r+Nat.clog 2 r

theorem reached (hr:2≤r) : tri r≤span r:=by
  have t:=Nat.le_pow_clog (by decide:1<2) r
  have :=tri_step (r-1)
  rw [Nat.sub_add_cancel (by omega)] at this
  unfold span
  omega

theorem increment (hr:2≤r) :
    (span (r+1)=span r+r ∧ time (r+1)=time r+1) ∨
    (span (r+1)=span r+r+r ∧ time (r+1)=time r+2):=by
  have t:=Nat.le_pow_clog (by decide:1<2) r
  have c:=tri_step (r-1)
  rw [Nat.sub_add_cancel (by omega)] at c
  rcases t.eq_or_lt with e|e
  · have j:Nat.clog 2 (r+1)=Nat.clog 2 r+1:=by
      have l:= (Nat.lt_clog_iff_pow_lt (by decide:1<2)).mpr
        (show 2^Nat.clog 2 r<r+1 by omega)
      have v:=(Nat.clog_le_iff_le_pow (by decide:1<2)).mpr
        (show r+1≤2^(Nat.clog 2 r+1) by rw [pow_succ];omega)
      omega
    right
    unfold span time
    rw [j,pow_succ,Nat.add_sub_cancel]
    omega
  have j:Nat.clog 2 (r+1)=Nat.clog 2 r:=le_antisymm
    ((Nat.clog_le_iff_le_pow (by decide)).mpr e) (Nat.clog_mono_right _ (by omega))
  left
  unfold span time
  rw [j,Nat.add_sub_cancel]
  omega

theorem batch (hm:0<m) (hr:2≤r) (later:Clear m (2^span r) 1 n) :
    Clear m 1 1 (n+time r):=by
  induction r,hr using Nat.le_induction generalizing n with
  | base=>
    have h:Clear m (1*2*2*2) 1 n:=by
      rw [show 1*2*2*2=2^span 2 by decide];exact later
    rw [show n+time 2=n+1+1+1 by rw [show time 2=3 by decide]]
    exact halve hm (by decide) (halve hm (by decide) (halve hm (by decide) h))
  | succ r hr ih=>
    have z:=Nat.pow_le_pow_right (by decide:0<2) (reached hr)
    rcases increment hr with ⟨f,g⟩|⟨f,g⟩
    · rw [show n+time (r+1)=n+1+time r by omega]
      rw [f,pow_add] at later
      exact ih (cut hm hr z later)
    rw [show n+time (r+1)=n+1+1+time r by omega]
    rw [f,pow_add,pow_add] at later
    exact ih (cut hm hr z (cut hm hr (z.trans (Nat.le_mul_of_pos_right _ (by positivity))) later))

#print axioms batch
end Torus.Refine.Warp
