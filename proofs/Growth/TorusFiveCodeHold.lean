import TorusFiveCodeTight
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {D:ℕ} {U:ℤ} {c:ZMod 3}

theorem freeze (hz:Lip 3 z) (ne:t≠j) (e:(3:ℤ)^(d+1)∣z (put i t.val)-z (put i j.val))
    (lim:∀r:T,r≠0→load 2 d r z (put i j.val)<3) :
    (3:ℤ)^(d+1+1)∣z (put i t.val)-z (put i j.val) := by
  rw [dy hz,pow_succ'] at e
  have E:=(mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp e
  obtain ⟨v,V⟩:=E
  have le:(v:T)=0:=by
    by_contra v0
    let r:=(v:T)/(t-j)
    have nr:r≠0:=div_ne_zero v0 (sub_ne_zero.mpr ne)
    have f:matchAt 3 d 0 r ((put t 0:ℤ)-put j 0)
        (child z i t.val-child z i j.val) := by
      rw [matchAt,Nat.cast_ofNat,V,mul_assoc,show 0+1+d=d+1 by omega,pow_succ]
      apply Int.ModEq.mul_left'
      rw [show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3]
      simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr ne)).symm
    have l:=lim r nr
    rw [load_step hz] at l
    have p:=single_le_sum (f:=fun y:ℕ=>wt 1 d r ((y:ℤ)-j.val) (child z i y-child z i j.val))
      (s:=range (3^1)) (fun _ _=>Nat.zero_le _) (mem_range.mpr (val_lt t))
    simp only [put_zero] at f
    have w:=wt_out ne 0 0 0 d r (child z i t.val-child z i j.val)
    simp only [put_zero,ite_eq_left f] at w
    change wt 1 d r ((t.val:ℤ)-j.val) _ ≤ load 1 d r (child z i) j.val at p
    rw [w] at p
    omega
  have g: (3:ℤ)∣v:=(ZMod.intCast_zmod_eq_zero_iff_dvd v 3).mp le
  rw [dy hz,V,pow_succ',pow_succ]
  exact mul_dvd_mul_left _ (mul_dvd_mul_left _ g)

theorem hold (hz:Lip 3 z) (flat:¬Active (root 3 z)) (B:Shared z c (d+1) U) (hd:2≤d+1)
    (ne:t≠j) (u:color z i t=c) (v:color z i j=c)
    (lim:∀r:T,r≠0→load 2 d r z (put i j.val)<3) :
    readAt z (d+1) U i t=readAt z (d+1) U i j := by
  have e:(3:ℤ)^(d+1)∣z (put i t.val)-z (put i j.val):=by
    simpa using dvd_sub (B _ _ u) (B _ _ v)
  have f:=freeze hz ne e lim
  have M:matchAt 3 (d+1) 0 0 ((put i t.val:ℤ)-put i j.val)
      (z (put i t.val)-z (put i j.val)):=by
    rw [matchAt,show 0+1+(d+1)=d+1+1 by omega]
    simpa [Int.modEq_iff_dvd] using dvd_sub_comm.mp f
  simpa using ((shared_match hz flat B hd v i t 0).mp M).2

#print axioms hold

end Torus.Pencil.Trio
