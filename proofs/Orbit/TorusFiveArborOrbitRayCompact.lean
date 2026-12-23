import TorusFiveArborOrbitRayTicket
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable [Fact p.Prime]
local notation "K" => ZMod p
local notation "Pt" => XY p
variable {F G W X₀:XY p→ZMod p} {O j₀ u v:XY p} {S:Finset (XY p)} {k h m:ℕ}
open ArcGap TangentProof Interp
variable {I:Type} [Fintype I] {U:I→XY p} {T:Tangents S d}
variable {f g:ℕ→(ZMod p)[X]} {A B:(ZMod p)[X]}

theorem reach_all (H:Arc S) (T:Tangents S d) (N:S.card+d=p+2) (D:0<d) (M:2*d+1<p)
    (Q:Shape n F) (U:n≤2*d) (R:ticket d n+2 < (S.filter fun i=>F i=0).card):
    ∀u∈S,F u=0:=by
  intro O O₁
  by_contra Y
  have Z:F≠0:=by intro L;apply Y;rw [L];rfl
  have C:1<n:=lt_of_not_ge fun E=>by have:=at_most_two H (Q.mono E) Z;omega
  obtain ⟨W,X₁,P⟩:=viewpoint H O₁ N D
  let V:=S.filter fun i=>F i=0
  have E:V⊆S.erase O:=by
    intro x X₂
    exact mem_erase.mpr ⟨fun I=>Y (I ▸ (mem_filter.mp X₂).2),(mem_filter.mp X₂).1⟩
  obtain ⟨u,M₁⟩:=card_pos.mp (show 0<V.card from lt_trans (by omega) R)
  obtain ⟨s,g,G⟩:=P.slice Q Z (by omega) (P.hz u (E M₁))
  have L:=G.top P Y
  subst s
  obtain ⟨F₁,J,J₁,J₂⟩:=reroute P G H T U (by omega) D (by omega) E
    (fun _ B=>(mem_filter.mp B).2) R
  rw [Nat.sub_self] at J
  exact J₂.not_ge (at_most_two H J J₁)

def cutoff (d:ℕ):=(2*d+19)*(d*d)+4*d+6

theorem tickets (H:n≤2*d) (R:s≤n):ticket d s+ticket d (n-s+1)+4*d+6≤cutoff d:=by
  unfold cutoff ticket
  have E:=Nat.mul_le_mul_right (d*d) (show s+(n-s+1)≤2*d+1 by omega)
  calc
    _=(s+(n-s+1))*(d*d)+18*d*d+4*d+6:=by ring
    _≤(2*d+1)*(d*d)+18*d*d+4*d+6:=by omega
    _=_:=by ring

theorem minimal_pair (H:Arc S) (T:Tangents S d) (N:S.card+d=p+2) (D:0<d)
    (R:cutoff d<S.card) (B:n≤2*d) (J:Shape n F) (Z:F≠0) (V:∀u∈S,F u=0)
    (L:∀m,Curved S m→n≤m) (O:Pt) (Y:O∈S):
    ∃W X₀ g,Viewpoint S O W X₀ ∧ Slice n W X₀ F 1 g:=by
  unfold cutoff at R
  obtain ⟨W,X₁,P⟩:=viewpoint H Y N D
  have E:(S.erase O).card=S.card-1:=card_erase_of_mem Y
  obtain ⟨u,M⟩:=card_pos.mp (show 0<(S.erase O).card by omega)
  obtain ⟨s,g,G⟩:=P.slice J Z (by omega) (P.hz u M)
  have A:=G.positive P H (by omega) V
  have U:=G.le
  have Jt:=tickets B U
  unfold cutoff at Jt
  obtain ⟨F₁,J₁,Z₁,V₁⟩:=reroute P G H T B (by omega) D A (V:=S.erase O) (L:=ticket d (n-s+1)+2)
    (Subset.refl _) (fun x X₂=>V x (mem_erase.mp X₂).2) (by omega)
  have V₂:=reach_all H T N D (by omega) J₁ (by omega) V₁
  have W₁:=L _ ⟨F₁,J₁,Z₁,V₂⟩
  have Q:s=1:=by omega
  subst s
  exact ⟨W,X₁,g,P,G⟩

theorem compact_conic (H:Arc S) (N:S.card+d=p+2) (D:0<d) (R:cutoff d<S.card):
    ∃F:Pt→K,Shape 2 F ∧ F≠0 ∧ (∀x∈S,F x=0) ∧
       ∀O∈S,∃W X₀ g,Viewpoint S O W X₀ ∧ Slice 2 W X₀ F 1 g:=by
  have U:=R
  unfold cutoff at U
  obtain ⟨T⟩:=tangents (Fact.out:p.Prime) (by omega) H N (by omega)
  have K₁:Curved S (2*d):=starting T D (by omega) (by omega)
  have Y:∃n,Curved S n:=⟨_,K₁⟩
  have A:=Nat.find_min' Y K₁
  obtain ⟨F,B,Z,V⟩:=Nat.find_spec Y
  have M:=minimal_pair H T N D R A B Z V (fun _=>Nat.find_min' Y)
  have C:=mirror H V (by omega) (by omega) M
  have C₁:2≤Nat.find Y:=by
    by_contra! L
    have Q:=at_most_two H (B.mono (by omega)) Z
    rw [filter_true_of_mem V] at Q
    omega
  rw [le_antisymm C C₁] at B M
  exact ⟨F,B,Z,V,M⟩

end
end Torus.OrbitRay
