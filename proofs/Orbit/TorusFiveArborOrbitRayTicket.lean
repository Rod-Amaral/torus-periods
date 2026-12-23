import TorusFiveArborOrbitRayCrowd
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

def ticket (d s:ℕ):=9*d*d+s*(d*d)

theorem price {L m n:ℕ} (H:n≤2*d) (R:s≤n) (W:ticket d s+L<m):
    (n-s+s+d)*(s+d)+L+s*(d*d)<m:=by
  have V:=Nat.mul_le_mul (show n-s+s+d≤3*d by omega) (show s+d≤3*d by omega)
  rw [show 3*d*(3*d)=9*d*d by ring] at V
  unfold ticket at W
  omega

theorem reroute (P:Viewpoint S O W X₀) (G:Slice n W X₀ F s g) (A:Arc S) (T:Tangents S d)
    (H:n≤2*d) (M:2*d<p) (D:0<d) (Y:0<s) {V:Finset (XY p)} {L:ℕ}
    (E:V⊆S.erase O) (R:∀u∈V,F u=0) (size:ticket d s+L<V.card):
    ∃Z:Pt→K, Shape (n-s+1) Z ∧ Z≠0 ∧ L<(S.filter fun i=>Z i=0).card:=by
  have LE:=G.le
  have small:2<p:=by omega
  have I₁:Nonempty ↥V:=by
    obtain ⟨u,U₁⟩:=card_pos.mp (show 0<V.card by omega)
    exact ⟨⟨u,U₁⟩⟩
  let U:↥V→Pt:=Subtype.val
  have V₁ (i:↥V):U i∈S.erase O:=E i.property
  obtain ⟨B⟩:=P.graph A T D V₁ Subtype.val_injective
  have C:=B.cost small (by omega) Y (by omega)
    (price H LE (L:=L) (by rwa [Fintype.card_coe])) (G.size s)
    (g:=fun j=> -g j) (by
      intro j J
      simp only [natDegree_neg]
      exact (G.size j).trans (by omega))
    (fun i=>G.equation (P.hz _ (V₁ i)) (R _ i.property))
  obtain ⟨B₁,Q,Q₁⟩:=C
  refine ⟨difference (n-s) W X₀ (g s) B₁,
    (P.binary_shape _ _).raise.sub (P.binary_shape _ _),
    P.difference_nonzero (G.size s) Q G.nz (by omega) small,Q₁.trans_le ?_⟩
  apply card_le_card_of_injOn U
  · intro i E₁
    exact mem_filter.mpr ⟨(mem_erase.mp (V₁ i)).2,
      (difference_calc (G.size s) Q (P.hz _ (V₁ i))).mpr (mem_filter.mp E₁).2⟩
  exact Subtype.val_injective.injOn

end
end Torus.OrbitRay
