import TorusFiveAxlePeriod
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

open Torus.TwentyFour

theorem Feasible.eight_changes (h:Feasible 2 3 5 z) : ¬ Prefix 2 3 1 z := by
  intro b
  let W (x:H) := ((z x.val/2:ℤ):H)
  have lim (x:H) : x.val<2^3 := x.val_lt
  have inj : Function.Injective (fun x:H => x.val) := ZMod.val_injective 8
  have share (x:H) : (4:H)*W (x+4)=4*W x := by
    have d : (4:ℤ) ∣ ((x+4).val:ℤ)-x.val := by revert x;decide
    have e : (4:ℤ) ∣ z (x+4).val-z x.val := h.lip (i:=2) (x:=x.val) (y:=(x+4).val) d
    unfold W
    rw [←sub_eq_zero,←mul_sub,←Int.cast_sub,←Int.cast_ofNat (R:=H) (n:=4),←Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
    omega
  have avoid {i j k:H} (ij:i≠j) (ik:i≠k) (jk:j≠k)
      (u v a b':H) (ja:j-i=a*u) (jb:W j-W i=a*v) (ka:k-i=b'*u) (kb:W k-W i=b'*v) : False := by
    apply h.free _ (lim i) _ (lim j) _ (lim k) (inj.ne ij) (inj.ne ik) (inj.ne jk)
    obtain ⟨m,rfl⟩ := ZMod.intCast_surjective u
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective v
    obtain ⟨c,rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨d,rfl⟩ := ZMod.intCast_surjective b'
    have xx (x:H) (t:ℤ) (e:x-i=(t:H)*m) :
        (x.val:ℤ)-i.val ≡ t*m [ZMOD (8:ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
        ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
      exact e
    have yy (x:H) (t:ℤ) (e:W x-W i=(t:H)*n) :
        2*z x.val-2*z i.val ≡ t*(4*n) [ZMOD (32:ℕ)] := by
      have d1 : (2:ℤ)∣z x.val-z i.val := b _ (lim i) _ (lim x)
      have eq : 2*z x.val-2*z i.val=4*(z x.val/2-z i.val/2) := by omega
      have mv : z x.val/2-z i.val/2 ≡ t*n [ZMOD (8:ℕ)] := by
        rw [←ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul]
        exact e
      rw [eq,mul_left_comm]
      exact mv.mul_left' (c:=4)
    exact ⟨c,d,m,4*n,xx j c ja,yy j c jb,xx k d ka,yy k d kb⟩
  let t := W 1-W 0
  let f (x : H) := W x-W 0-t*x
  have good : Good f := by
    refine ⟨by simp [f],by simp [f,t],?_,?_⟩
    · intro x
      have m : (4:H)*4=0 := by decide
      unfold f
      linear_combination share x - t*m
    intro i j k ij ik jk c
    constructor
    · intro a b
      unfold f at a b
      exact avoid ij ik jk 1 (c+t) (j-i) (k-i) (by ring)
        (by linear_combination a) (by ring) (by linear_combination b)
    intro a b
    unfold f at a b
    apply avoid ij ik jk c (1+t*c) (f j-f i) (f k-f i)
    · unfold f; linear_combination a
    · unfold f; linear_combination t*a
    · unfold f; linear_combination b
    unfold f; linear_combination t*b
  exact no_flat good good.mirror

#print axioms Feasible.eight_changes
end Torus.Pencil
