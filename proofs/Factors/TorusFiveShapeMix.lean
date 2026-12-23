import TorusFiveShapeMetric
namespace Torus.Dyadic
open Pencil Torus.Tree Digits
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {i l q:ZMod 2}

structure Layer (a:ℕ) where
  z : ℕ→ℤ
  rep : ∀ x:ℕ,z (x%2^a)=z x
  lim : ∀ x:ℕ,0≤z x ∧ z x<(2:ℤ)^(2*a-2)
  ok : Feasible 2 a (2*a-1) z

@[ext] theorem Layer.ext {P Q:Layer a} (e:∀ x,P.z x=Q.z x) : P=Q := by
  cases P;cases Q; congr;exact funext e

abbrev Sign := {v:ZMod 2→ Fin 4 // (v 0).val%2≠(v 1).val%2}



theorem signs : Fintype.card Sign=8 := by decide +kernel

variable (v:Sign) (f:ZMod 2→Layer a)

def mix (x:ℕ) : ℤ := ((v.val x).val:ℤ)+4*(f x).z (x/2)

theorem mix_read (i:ZMod 2) (x:ℕ) : mix v f (put i x)=(v.val i).val+4*(f i).z x := by
  rw [mix,put_cast,put_div]

theorem mix_gap (li:l≠i) (x y:ℕ) : ¬(2:ℤ)∣mix v f (put l y)-mix v f (put i x) := by
  rw [mix_read,mix_read]
  have e:=v.property
  rcases (by decide : ∀ i l:ZMod 2,l≠i → i=0 ∧ l=1 ∨ i=1 ∧ l=0) i l li with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem mix_close (i:ZMod 2) (h:(2:ℤ)^(j+1)∣(put i y:ℤ)-put i x) :
    (2:ℤ)^(j+2)∣mix v f (put i y)-mix v f (put i x) := by
  rw [dx,pow_succ',Nat.cast_ofNat,mul_dvd_mul_iff_left (by decide:(2:ℤ)≠0)] at h
  rw [mix_read,mix_read,add_sub_add_left_eq_sub,←mul_sub,show j+2=2+j by omega,pow_add]
  exact mul_dvd_mul_left (4:ℤ) ((f i).ok.lip h)

theorem mix_lip : Lip 2 (mix v f) := by
  intro j x y h
  cases j with
  | zero => simp
  | succ j =>
    have e : (x:ZMod 2)=y := by
      rw [← Int.cast_natCast x,← Int.cast_natCast y,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
      exact (dvd_pow_self _ (Nat.succ_ne_zero j)).trans h
    rw [←put_self 2 x,←put_self 2 y,e] at h ⊢
    exact (pow_dvd_pow _ (Nat.le_succ (j+1))).trans (mix_close v f _ h)

theorem mix_rep (x:ℕ) : mix v f (x%2^(a+1))=mix v f x := by
  have e : (↑(x%2^(a+1)):ZMod 2)=x :=
    (ZMod.natCast_eq_natCast_iff ..).mpr ((Nat.mod_modEq x _).of_dvd
      (dvd_pow_self _ (Nat.succ_ne_zero a)))
  rw [mix,mix,e,pow_succ,Nat.mod_mul_left_div_self,(f _).rep]

theorem mix_lim (ha:0<a) (x:ℕ) :
    0≤mix v f x ∧ mix v f x<(2:ℤ)^(2*(a+1)-2) := by
  have hv := (v.val x).isLt
  have w:=(f x).lim (x/2)
  rw [mix,show 2*(a+1)-2=2+(2*a-2) by omega,pow_add]
  norm_num
  omega

#print axioms signs
#print axioms mix_lip
#print axioms mix_rep
#print axioms mix_lim
end Torus.Dyadic
