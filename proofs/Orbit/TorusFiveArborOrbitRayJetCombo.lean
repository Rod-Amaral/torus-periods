import TorusFiveArborOrbitRayJetRank

namespace Torus.OrbitRay.Jet
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

open Module

abbrev Combo (K:Type) [Field K] (d e n:ℕ):=Filtered K (n+e) × Filtered K (n+d)

theorem degF (h:Filtered K n):h.val.totalDegree≤n:=(mem_restrictTotalDegree _ _ _).mp h.property

def combo (F G:Plane K) (n:ℕ):
    Combo K F.totalDegree G.totalDegree n→ₗ[K]Filtered K (n+F.totalDegree+G.totalDegree) where
  toFun y:=⟨F*y.1.val+G*y.2.val,by
    apply (mem_restrictTotalDegree _ _ _).mpr
    apply (totalDegree_add _ _).trans
    have :=degF y.1
    have :=degF y.2
    exact max_le ((totalDegree_mul ..).trans (by omega)) ((totalDegree_mul ..).trans (by omega))⟩
  map_add' u v:=by
    apply Subtype.ext
    change F*(_+_)+G*(_+_)=_+_
    rw [mul_add,mul_add]
    ring
  map_smul' c y:=by
    apply Subtype.ext
    change F*(c • y.1.val)+G*(c • y.2.val)=c • (_+_)
    rw [mul_smul_comm,mul_smul_comm,smul_add]

def relations (F G:Plane K) (n:ℕ):Filtered K n→ₗ[K]Combo K F.totalDegree G.totalDegree n where
  toFun y:=(⟨y.val*G,(mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_mul ..).trans (Nat.add_le_add_right (degF y) _))⟩,
    -⟨y.val*F,(mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_mul ..).trans (Nat.add_le_add_right (degF y) _))⟩)
  map_add' u v:=by
    apply Prod.ext
    · exact Subtype.ext (add_mul u.val v.val G)
    exact Subtype.ext (show -((u.val+v.val)*F)=-(u.val*F)+ -(v.val*F) by ring)
  map_smul' c y:=by
    apply Prod.ext
    · exact Subtype.ext (smul_mul_assoc c y.val G)
    exact Subtype.ext (show -((c • y.val)*F)=c • -(y.val*F) by rw [smul_mul_assoc,smul_neg])

theorem member_relations (pF:Prime F) (dv:¬F∣G) (n:ℕ):
    LinearMap.ker (combo F G n)≤LinearMap.range (relations F G n):=by
  rintro ⟨u,v⟩ h
  have E:F*u.val+G*v.val=0:=congrArg Subtype.val (LinearMap.mem_ker.mp h)
  have D:F∣G*v.val:=⟨-u.val,by rw [mul_neg];linear_combination E⟩
  obtain ⟨t,Z⟩:=(pF.dvd_or_dvd D).resolve_left dv
  have T:t.totalDegree≤n:=by
    by_cases h:t=0
    · simp [h]
    have V:=degF v
    rw [Z,deg_mul pF.ne_zero h] at V
    omega
  have Y:u.val= -(t*G):=by
    apply mul_left_cancel₀ pF.ne_zero
    rw [Z] at E
    linear_combination E
  let a:Filtered K n:=⟨t,(mem_restrictTotalDegree _ _ _).mpr T⟩
  refine ⟨-a,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · exact show (-t)*G=u.val by rw [neg_mul,Y]
  exact show -((-t)*F)=v.val by rw [neg_mul,neg_neg,Z,mul_comm]

end
end Torus.OrbitRay.Jet
