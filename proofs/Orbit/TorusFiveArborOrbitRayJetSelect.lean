import TorusFiveArborOrbitRayJetPower

namespace Torus.OrbitRay.Jet
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

open Module

variable {D:Derivation K (Plane K) (Plane K)} {x y:Bool→K}
  {I:Type} [Fintype I] {w₀:I→Bool→K} {p r s:ℕ}

theorem Regular.prescribe [CharP K p] (A:Regular D x) (hr:r≤p) (u:ℕ→K):
    ∃T:Plane K,∀j<r,eval x (jet D j T)=u j:=by
  induction r with
  | zero=>exact ⟨0,fun j hj=>by omega⟩
  | succ r ih=>
    obtain ⟨T,E⟩:=ih (by omega)
    obtain ⟨U,L,J⟩:=A.order (p:=p) (r:=r) (by omega)
    let a:=(u r-eval x (jet D r T))/eval x (jet D r U)
    refine ⟨T+a • U,?_⟩
    intro j hj
    rw [map_add,map_smul,map_add,smul_eq_C_mul,map_mul,eval_C]
    by_cases h:j=r
    · subst j
      rw [show a*eval x (jet D r U)=u r-eval x (jet D r T) from div_mul_cancel₀ _ J]
      ring
    rw [L _ (by omega),E _ (by omega),mul_zero,add_zero]

theorem separate_plane (B:Function.Injective w₀) (i:I):
    ∃J:Plane K,eval (w₀ i) J=1 ∧ ∀j:I,j≠i→eval (w₀ j) J=0:=by
  have E (j:I):∃H:Plane K,eval (w₀ i) H=1 ∧ (j≠i→eval (w₀ j) H=0):=by
    by_cases d:j=i
    · exact ⟨1,map_one _,fun h=>(h d).elim⟩
    obtain ⟨b,hb⟩:=Function.ne_iff.mp (B.ne (Ne.symm d))
    refine ⟨(X b-C (w₀ j b))*C ((w₀ i b-w₀ j b)⁻¹),?_,?_⟩
    · simp [mul_inv_cancel₀ (sub_ne_zero.mpr hb)]
    simp
  choose H Z V using E
  refine ⟨∏j,H j,?_,?_⟩
  · rw [map_prod]
    simp [Z]
  intro j nej
  rw [map_prod]
  exact prod_eq_zero (mem_univ j) (V j nej)

theorem jet_separate [CharP K p] (hp:0<p) (hr:r≤p)
    (B:Function.Injective w₀) (S:∀i,Regular D (w₀ i)) (i:I) (j:Fin r):
    ∃F:Plane K,∀a:I,∀b:Fin r,
      eval (w₀ a) (jet D b.val F)=if (i,j)=(a,b) then 1 else 0:=by
  obtain ⟨J,U,V⟩:=separate_plane B i
  obtain ⟨T,E⟩:=(S i).prescribe hr (fun k=>if j.val=k then 1 else 0)
  refine ⟨J^p*T,?_⟩
  intro a b
  rw [killed (frob_kill (p:=p) D J),map_mul,map_pow]
  by_cases ne:i=a
  · subst a
    rw [U,one_pow,one_mul,E _ b.isLt]
    simp [Fin.ext_iff]
  rw [V _ (Ne.symm ne),zero_pow hp.ne',zero_mul]
  simp [ne]

end
end Torus.OrbitRay.Jet
