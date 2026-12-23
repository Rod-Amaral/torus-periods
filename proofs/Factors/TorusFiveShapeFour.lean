import TorusFiveShapeEquiv
namespace Torus.Dyadic
open Pencil Torus.Tree Digits
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {i l q:ZMod 2}

def quartet (u v:Fin 4) (x:ℕ) : ℤ :=
  ((u.val:ℤ)+((v.val:ℤ)-u.val)*(x%4:ℕ)+2*((x%4/2:ℕ):ℤ))%4

set_option maxHeartbeats 1500000 in
theorem quartet_test : ∀ u v x y k:Fin 4,x≠y → x≠k → y≠k →
    ¬(4:ℤ) ∣ ((y.val:ℤ)-x.val)*(quartet u v k-quartet u v x)-
    (quartet u v y-quartet u v x)*((k.val:ℤ)-x.val) := by
  decide +kernel

theorem quartet_lip (u v:Fin 4) : Lip 2 (quartet u v) := by
  intro j x y h
  by_cases le:2≤j
  · have eq : x%4=y%4:=mod_nat.mp ((pow_dvd_pow _ le).trans h)
    simp only [quartet,eq,sub_self,dvd_zero]
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · simp
  norm_num at h ⊢
  have g : (2:ℤ) ∣ (((y%4:ℕ):ℤ)-((x%4:ℕ):ℤ)):=by omega
  have e:=dvd_mul_of_dvd_right g ((v.val:ℤ)-u.val)
  rw [mul_sub] at e
  unfold quartet
  omega

theorem quartet_free (u v:Fin 4) : Free 2 2 8 (quartet u v) := by
  intro x hx y hy k hk xy xk yk h
  obtain ⟨r,s,a,b,rx,ry,sx,sy⟩:=h
  have first : (y:ℤ)-x≡r*a [ZMOD 4] := rx
  have last : (k:ℤ)-x≡s*a [ZMOD 4] := sx
  have pull {Y B:ℤ} (h:2*Y-2*quartet u v x≡B [ZMOD 8]) :
      Y-quartet u v x≡B/2 [ZMOD 4] ∧ B=2*(B/2) := by
    rw [Int.modEq_iff_dvd] at h ⊢;omega
  obtain ⟨py,by'⟩:=pull (Y:=quartet u v y) (B:=r*b) ry
  obtain ⟨pk,bk⟩:=pull (Y:=quartet u v k) (B:=s*b) sy
  have det:r*a*(s*b/2)=(r*b/2)*(s*a) := by
    apply mul_left_cancel₀ (by decide:(2:ℤ)≠0)
    rw [mul_left_comm,←bk,←mul_assoc 2,←by']
    ring
  have d:=(first.mul pk)
  rw [det] at d
  exact quartet_test u v ⟨x,hx⟩ ⟨y,hy⟩ ⟨k,hk⟩
    (fun e => xy (congrArg Fin.val e)) (fun e => xk (congrArg Fin.val e))
    (fun e => yk (congrArg Fin.val e)) (Int.modEq_iff_dvd.mp ((py.mul last).trans d.symm))

def base (u v:Fin 4) : Layer 2 :=
  ⟨quartet u v,by intro x;simp [quartet],by intro x;unfold quartet;norm_num;omega,
    quartet_lip u v,quartet_free u v⟩

#print axioms quartet_test
#print axioms quartet_lip
#print axioms quartet_free
end Torus.Dyadic
