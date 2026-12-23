import TorusFiveSyncRatio
import TorusFiveBinaryCompress

namespace Torus.BinaryThree
open Pencil Torus.Tree Finset
variable {n:ℕ}

theorem half_parameters {r s u v w:ℤ} (a:r*u=2*v) (b:s*u=2*w) (t:ℤ) :
    ∃ R S T U:ℤ, r*t=R*T ∧ s*t=S*T ∧ v=R*U ∧ w=S*U := by
  by_cases d : 2∣u
  · obtain ⟨z,rfl⟩ := d
    rw [mul_left_comm] at a b
    exact ⟨r,s,t,z,rfl,rfl,by omega,by omega⟩
  have p := Nat.prime_iff_prime_int.mp Nat.prime_two
  obtain ⟨i,rfl⟩ := (p.dvd_or_dvd (show (2:ℤ)∣r*u from ⟨v,a⟩)).resolve_right d
  obtain ⟨j,rfl⟩ := (p.dvd_or_dvd (show (2:ℤ)∣s*u from ⟨w,b⟩)).resolve_right d
  norm_num at a b
  rw [mul_assoc] at a b
  exact ⟨i,j,2*t,u,by ring,by ring,by omega,by omega⟩

theorem Transversal.critical (hn:0<n) (t:Transversal n) :
    ∃ z, Feasible 2 (n+1) (2*(n+1)-1) z ∧ Prefix 2 (n+1) 1 z := by
  obtain ⟨g,cap,X,Y⟩ := t
  let z (x:ℕ) := 2*(g (x:H n)).2
  have ex (x:ℕ) : (x:ℤ) ≡ (g (x:H n)).1 [ZMOD (M n:ℕ)] := by
    rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast, X]
  have inj {x y:ℕ} (hx:x<M n) (hy:y<M n) (ne:x≠y) : (x:H n)≠y := by
    intro e
    exact ne (((ZMod.natCast_eq_natCast_iff ..).mp e).eq_of_lt_of_lt hx hy)
  refine ⟨z,⟨?_,?_⟩,fun x _ y _ => by simp only [z,pow_one,←mul_sub];exact dvd_mul_right _ _⟩
  · intro j x y h
    by_cases le:n+1≤j
    · have eq : (x:H n)=y := (ZMod.natCast_eq_natCast_iff ..).mpr
        (Digits.mod_nat.mp ((pow_dvd_pow _ le).trans h))
      simp [z,eq]
    unfold z
    rw [←mul_sub]
    apply Y _ _ _ (by omega)
    have div : (2:ℤ)^j ∣ (M n:ℤ) := by
      rw [M,Nat.cast_pow,Nat.cast_ofNat];exact pow_dvd_pow _ (by omega)
    exact ((((ex y).sub (ex x)).of_dvd div).dvd_iff).mp h
  · intro i hi j hj k hk ij ik jk
    rintro ⟨r,s,t,u,rx,ry,sx,sy⟩
    have div : (4:ℤ) ∣ (↑(2^(2*(n+1)-1):ℕ):ℤ) := by
      rw [Nat.cast_pow,Nat.cast_ofNat]
      exact pow_dvd_pow (2:ℤ) (by omega:2≤2*(n+1)-1)
    have eq (x:ℕ) : (2:ℤ)*z x-2*z i=4*((g (x:H n)).2-(g (i:H n)).2) := by unfold z;ring
    change (2:ℤ)*z j-2*z i ≡ r*u [ZMOD (2^(2*(n+1)-1):ℕ)] at ry
    change (2:ℤ)*z k-2*z i ≡ s*u [ZMOD (2^(2*(n+1)-1):ℕ)] at sy
    rw [eq] at ry sy
    obtain ⟨v,hv⟩ := ((ry.of_dvd div).dvd_iff).mp (dvd_mul_right _ _)
    obtain ⟨w,hw⟩ := ((sy.of_dvd div).dvd_iff).mp (dvd_mul_right _ _)
    have reduce {x y:ℤ} (h:4*x ≡ 4*y [ZMOD (2^(2*(n+1)-1):ℕ)]) :
        x ≡ y [ZMOD (2^(n+n-1):ℕ)] := by
      rw [show 2*(n+1)-1=2+(n+n-1) by omega,pow_add,Nat.cast_mul] at h
      exact Int.ModEq.mul_left_cancel' (by decide:(4:ℤ)≠0) h
    rw [hv] at ry
    rw [hw] at sy
    rw [show (4:ℤ)=2*2 by decide,mul_assoc] at hv hw
    obtain ⟨R,S,T,U,a,b,c,d⟩ := half_parameters hv hw t
    obtain ⟨r',s',t',u',a',b',c',d'⟩ := half_parameters c.symm d.symm T
    rw [a,a'] at rx
    rw [b,b'] at sx
    have jv := reduce ry
    have kw := reduce sy
    rw [c'] at jv
    rw [d'] at kw
    exact cap _ _ _ (inj hi hj ij) (inj hi hk ik) (inj hj hk jk)
      ⟨r',s',t',u',((ex j).sub (ex i)).symm.trans rx,jv,
        ((ex k).sub (ex i)).symm.trans sx,kw⟩

#print axioms Transversal.critical
end Torus.BinaryThree
