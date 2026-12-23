import TorusFiveArborOrbitRayTrioMany
namespace Torus.Duplex.Gold
open Finset
open scoped Classical
variable {q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

theorem nz (R:q%60=59) {n:ℕ} (H:0<n) (G:n<59): (n:F)≠0:=by
  intro E
  exact Nat.not_dvd_of_pos_of_lt H (by omega:q>n) ((ZMod.natCast_eq_zero_iff n q).mp E)

theorem pentagon {K:Type} [Field K] [CharP K q] (R:q%60=59)
    {x:K} (H:IsPrimitiveRoot x 5):∃w:K,w^2=5 ∧ w^q=w:=by
  have E:=H.pow_eq_one
  have C:x^4+x^3+x^2+x+1=0:=by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (H.ne_one (by decide)))
    linear_combination E
  have P:x^q=x^4:=by
    rw [show q=5*(q/5)+4 by omega,pow_add,pow_mul,E,one_pow,one_mul]
  have D:(x^4)^q=x:=by
    rw [←pow_mul,mul_comm,pow_mul,P,←pow_mul,show 4*4=5*3+1 by decide,
      pow_add,pow_mul,E,one_pow,one_mul,pow_one]
  refine ⟨(x+x^4)+(x+x^4)+1,?_,?_⟩
  · linear_combination 4*C+(4*x^3+8)*E
  rw [add_pow_char,add_pow_char,add_pow_char,P,D,one_pow]
  ring

theorem five (R:q%60=59):IsSquare (5:F):=by
  let K:=AlgebraicClosure F
  let f:F→+*K:=algebraMap F K
  have V:(5:F)≠0:=by simpa using nz R (n:=5) (by decide) (by decide)
  have W:(5:K)≠0:=by simpa only [map_ofNat,map_zero] using (show f 5≠f 0 from (f.injective.ne V))
  let _ : NeZero (5:K):=⟨W⟩
  obtain ⟨x,H⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 5
  obtain ⟨w,T,Y⟩:=pentagon R H
  have U:w≠0:=by intro E;rw [E] at T;exact W (by simpa using T.symm)
  rw [FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n];omega) V,ZMod.card]
  apply f.injective
  simp only [map_pow,map_one,map_ofNat]
  apply mul_right_cancel₀ U
  rw [←T,←pow_mul,←pow_succ,show 2*(q/2)+1=q by omega,Y,one_mul]

theorem root (R:q%60=59):∃w:F,w^2=w+1:=by
  obtain ⟨v,V⟩:=five R
  have S:(2:F)≠0:=by simpa using nz R (n:=2) (by decide) (by decide)
  refine ⟨(v+1)/2,?_⟩
  field_simp
  linear_combination -V

end Torus.Duplex.Gold
