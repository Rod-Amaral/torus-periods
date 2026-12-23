import TorusFiveArborOrbitRayPiece

namespace Torus.OrbitRay.Jet
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

variable {I:Type} [Fintype I] {t z:I→K} {i j k:I} {p:ℕ}

variable [Fintype K]

variable {R:Plane K}

theorem Envelope.exception (A:Envelope t z d F) (P:Prime G) (U:G.totalDegree≤2)
    (Q:¬G∣H) (V:F=G*H*R^2) (W:2<Fintype.card I):
    ∃J:Finset I,Fintype.card I≤J.card+4*d ∧
      ∀i∈J,∀x∈piece t z G i,MvPolynomial.eval x H≠0:=by
  obtain ⟨i⟩:=Fintype.card_pos_iff.mp (show 0<Fintype.card I by omega)
  have D:G∣F:=⟨H*R^2,by rw [V,mul_assoc]⟩
  have B:H.totalDegree≤2*d:=by
    apply le_trans _ A.bound
    apply deg_dvd (show F≠0 from fun e=>A.along_ne i (by rw [e,map_zero]))
    exact ⟨G*R^2,by rw [V];ring⟩
  let T (i:I):=(piece t z G i).filter fun x=>MvPolynomial.eval x H=0
  let J:=univ.filter fun i=>T i=∅
  refine ⟨J,?_,?_⟩
  · have Z:=finite_bezout P Q ((univ\J).biUnion T)
      (fun x h=>by
        obtain ⟨i,_,M⟩:=mem_biUnion.mp h
        exact A.in_piece D (mem_filter.mp M).1)
      (fun x h=>by
        obtain ⟨i,_,M⟩:=mem_biUnion.mp h
        exact (mem_filter.mp M).2)
    have E:Set.PairwiseDisjoint (↑(univ\J):Set I) T:=by
      intro i _ j _ e
      exact Disjoint.mono (filter_subset ..) (filter_subset ..) (A.separate D e)
    rw [card_biUnion E] at Z
    have B₁:=Nat.mul_le_mul U B
    have L:(univ\J).card≤∑i∈univ\J,(T i).card:=by
      conv_lhs=>rw [←mul_one (univ\J).card,←sum_const_nat (f:=fun _:I=>1) (fun _ _=>rfl)]
      apply sum_le_sum
      intro i h
      exact card_pos.mpr (ne_empty_iff_nonempty.mp fun e=>
        (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,e⟩))
    have R₁:=card_sdiff_add_card_eq_card (subset_univ J)
    rw [card_univ] at R₁
    omega
  intro i h x M Y
  have L:x∈T i:=mem_filter.mpr ⟨M,Y⟩
  rw [(mem_filter.mp h).2] at L
  exact notMem_empty _ L

end
end Torus.OrbitRay.Jet
