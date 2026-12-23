import TorusFiveShapeMix
namespace Torus.Dyadic
open Pencil Torus.Tree Digits
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {i l q:ZMod 2}

variable (v:Sign) (f:ZMod 2→Layer a)

def tip (i:ZMod 2) (x:ℕ) := Torus.Tree.pt 2 (mix v f) (put i x)

theorem mix_pair (ha:0<a) (hx:x<2^a) (hy:y<2^a) (hk:k<2^a)
    (xy:put i x≠put i y) (xk:put i x≠put l k) (yk:put i y≠put l k)
    (h:Flat (2^(a+1)) (2^(2*(a+1)-1)) (tip v f i x) (tip v f i y) (tip v f l k)) : False := by
  by_cases li:l=i
  · subst l
    apply (f i).ok.free _ hx _ hy _ hk (fun e => xy (e ▸ rfl))
      (fun e => xk (e ▸ rfl)) (fun e => yk (e ▸ rfl))
    apply Flat.line
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
    rw [show 2*(a+1)-1=2+(2*a-1) by omega,pow_succ' _ a,pow_add _ 2] at h
    apply shrink (by decide:(2:ℤ)≠0) (by decide:(2:ℤ)^2≠0) h <;>
      simp only [tip,Torus.Tree.pt,mix_read,dx,Nat.cast_ofNat] <;> ring
  apply exclude (s:=1) (T:=2) Nat.prime_two (by omega) (by omega) _ _ _ _ h
  · simp only [tip,Torus.Tree.pt,dx,pow_one];exact dvd_mul_right _ _
  · intro d
    exact xy ((mod_nat.mp d).eq_of_lt_of_lt (put_lt i hx) (put_lt i hy))
  · simp only [tip,Torus.Tree.pt,Nat.cast_ofNat,←mul_sub,show (2:ℤ)^2=2*2 by decide,
      mul_dvd_mul_iff_left (by decide:(2:ℤ)≠0)]
    exact mix_gap v f li x k
  intro j hj lt q
  refine ⟨by omega,?_⟩
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  simp only [tip,Torus.Tree.pt,←mul_sub,pow_succ' _ (j+1+1)]
  exact mul_dvd_mul_left _ (mix_close v f i q)

theorem mixed (ha:0<a) : Feasible 2 (a+1) (2*(a+1)-1) (mix v f) := by
  refine ⟨mix_lip v f,?_⟩
  intro x hx y hy k hk xy xk yk h
  obtain ⟨i,x,px,rfl⟩:=breakdown hx
  obtain ⟨l,y,py,rfl⟩:=breakdown hy
  obtain ⟨q,k,pk,rfl⟩:=breakdown hk
  obtain ⟨r,s,t,u,p,b,c,d⟩:=h
  simp only [Nat.cast_pow,Nat.cast_ofNat] at p b c d
  have g : Flat (2^(a+1)) (2^(2*(a+1)-1)) (tip v f i x) (tip v f l y) (tip v f q k) :=
    ⟨r*t,r*u,s*t,s*u,p.symm,b.symm,c.symm,d.symm,by ring⟩
  rcases (by decide : ∀ i l q:ZMod 2,i=l ∨ i=q ∨ l=q) i l q with rfl|rfl|rfl
  · exact mix_pair v f ha px py pk xy xk yk g
  · exact mix_pair v f ha px pk py xk xy yk.symm g.swap
  exact mix_pair v f ha py pk px yk xy.symm xk.symm g.rotate

def combine (ha:0<a) : Layer (a+1) :=
  ⟨mix v f,mix_rep v f,mix_lim v f ha,mixed v f ha⟩

#print axioms mix_pair
#print axioms mixed
end Torus.Dyadic
