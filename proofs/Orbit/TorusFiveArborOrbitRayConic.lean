import TorusFiveArborOrbitRayMirror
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

def limit (d:ℕ):=2*budget d+4*d+6

def Curved (S:Finset (XY p)) (n:ℕ):Prop:=
  ∃F:Pt→K,Shape n F ∧ F≠0 ∧ ∀x∈S,F x=0

theorem minimal_slice (H:Arc S) (T:Tangents S d) (N:S.card+d=p+2) (D:0<d)
    (R:limit d<S.card) (B:n≤2*d) (J:Shape n F) (Z:F≠0) (V:∀u∈S,F u=0)
    (L:∀m,Curved S m→n≤m) (O:Pt) (Y:O∈S):
    ∃W X₀ g,Viewpoint S O W X₀ ∧ Slice n W X₀ F 1 g:=by
  unfold limit at R
  obtain ⟨W,X₁,P⟩:=viewpoint H Y N D
  have E:(S.erase O).card=S.card-1:=card_erase_of_mem Y
  obtain ⟨u,M⟩:=card_pos.mp (show 0<(S.erase O).card by omega)
  obtain ⟨s,g,G⟩:=P.slice J Z (by omega) (P.hz u M)
  have A:=G.positive P H (by omega) V
  have U:=G.le
  obtain ⟨F₁,J₁,Z₁,V₁⟩:=reduce P G H T B (by omega) D A (V:=S.erase O) (L:=budget d+2)
    (Subset.refl _) (fun x X₂=>V x (mem_erase.mp X₂).2) (by omega)
  have V₂:=complete H T N D (by omega) J₁ (by omega) V₁
  have W₁:=L _ ⟨F₁,J₁,Z₁,V₂⟩
  have Q:s=1:=by omega
  subst s
  exact ⟨W,X₁,g,P,G⟩

theorem conic (H:Arc S) (N:S.card+d=p+2) (D:0<d) (R:limit d<S.card):
    ∃F:Pt→K,Shape 2 F ∧ F≠0 ∧ (∀x∈S,F x=0) ∧
       ∀O∈S,∃W X₀ g,Viewpoint S O W X₀ ∧ Slice 2 W X₀ F 1 g:=by
  have U:=R
  unfold limit at U
  obtain ⟨T⟩:=tangents (Fact.out:p.Prime) (by omega) H N (by omega)
  have K₁:Curved S (2*d):=starting T D (by omega) (by omega)
  have Y:∃n,Curved S n:=⟨_,K₁⟩
  have A:=Nat.find_min' Y K₁
  obtain ⟨F,B,Z,V⟩:=Nat.find_spec Y
  have M:=minimal_slice H T N D R A B Z V (fun _=>Nat.find_min' Y)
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
