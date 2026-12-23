import TorusFiveArborOrbitRayException

namespace Torus.OrbitRay.Jet
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

variable {I:Type} [Fintype I] {t z:I→K} {i j k:I} {p:ℕ}

variable [Fintype K]

variable {R:Plane K}

theorem Envelope.perfect (A:Envelope t z d F) (P:Prime G) (U:G.totalDegree≤2)
    (V:F=G*H*R^2) (M:∀x∈piece t z G i,MvPolynomial.eval x H≠0):
    ∃s u:K,u≠0 ∧ traceOn t z i G=(X-C s)^2*C u:=by
  have B:G∣F:=⟨H*R^2,by rw [V,mul_assoc]⟩
  have T:=A.root_list B i
  have D:=A.factor B i
  obtain ⟨s,S⟩:=Multiset.card_pos_iff_exists_mem.mp
    (show 0<(traceOn t z i G).roots.card by rw [T.1];exact prime_deg P)
  have Z:Multiset.count s (traceOn t z i H).roots=0:=by
    apply Multiset.count_eq_zero.mpr
    intro W
    have Q:H∣F:=⟨G*R^2,by rw [V];ring⟩
    apply M _ (mem_image.mpr ⟨s,Multiset.mem_toFinset.mpr S,rfl⟩)
    rw [←traceOn_eval]
    exact (mem_roots (A.factor Q i).1).mp W
  have Y:=A.along_ne i
  have X₀:=congrArg roots (A.along i)
  rw [V,map_mul,map_mul,map_pow] at X₀ Y
  rw [roots_mul Y,roots_mul (left_ne_zero_of_mul Y),roots_pow,roots_pow] at X₀
  have C₁:=congrArg (Multiset.count s) X₀
  rw [Multiset.count_add,Multiset.count_add,Multiset.count_nsmul,Multiset.count_nsmul,Z] at C₁
  have :=Multiset.count_pos.mpr S
  have J:Multiset.replicate 2 s=(traceOn t z i G).roots:=by
    apply Multiset.eq_of_le_of_card_le (Multiset.le_count_iff_replicate_le.mp (by omega))
    rw [Multiset.card_replicate]
    exact T.1.le.trans U
  have W:=prod_multiset_X_sub_C_dvd (traceOn t z i G)
  rw [←J,Multiset.map_replicate,Multiset.prod_replicate] at W
  obtain ⟨Q,L⟩:=W
  have E:=right_ne_zero_of_mul (ne_of_eq_of_ne L.symm D.1)
  have D₀:=D.2.1.le.trans U
  rw [L,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) E,natDegree_pow,natDegree_X_sub_C] at D₀
  obtain ⟨u,rfl⟩:=natDegree_eq_zero.mp (show Q.natDegree=0 by omega)
  exact ⟨s,u,C_ne_zero.mp E,L⟩

theorem Cloud.quad_cover [CharP K p] (A:Cloud t z)
    (fixed:∀x:K,x^p=x) (N:Fintype.card K=p) (R:129*d+128≤p)
    (L:Fintype.card I+d=p+1) (B:(2:K)≠0):
    ∃G:Plane K,Prime G ∧ G.totalDegree≤2 ∧ ∃J:Finset I,
      Fintype.card I≤J.card+4*d ∧
      ∀i∈J,∃s u:K,u≠0 ∧ traceOn t z i G=(X-C s)^2*C u:=by
  have C₁:2<Fintype.card I:=by omega
  obtain ⟨F,W⟩:=A.cover (d:=d) (by omega)
  obtain ⟨G,H,T,P,Q,V⟩:=W.single B C₁
  have U:=W.low fixed N R P ⟨H*T^2,by rw [V,mul_assoc]⟩
  obtain ⟨J,M,X₀⟩:=W.exception P U Q V C₁
  exact ⟨G,P,U,J,M,fun i h=>W.perfect P U V (X₀ i h)⟩

end
end Torus.OrbitRay.Jet
