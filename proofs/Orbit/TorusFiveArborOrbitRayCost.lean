import TorusFiveArborOrbitRayWeights
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable [Fact p.Prime]
local notation "K" => ZMod p
variable {f g:ℕ→(ZMod p)[X]} {P M V:(ZMod p)[X]} {t y:ZMod p}
variable {I:Type} [Fintype I] {t₀ z u:I→ZMod p} {H:I→I→ZMod p}
variable {L:ℕ} {h:I→Fin d × Fin d→ZMod p} {e:ZMod p}

structure TangentGraph (d:ℕ) (t₀ z:I→ZMod p) where
  inj : Function.Injective t₀
  Q : (ZMod p)[X]
  small : Q.natDegree≤d
  nz : Q≠0
  eps : ZMod p
  co : I→Fin d × Fin d→ZMod p
  symm : ∀i j,(Q.eval (t₀ i)+Q.eval (t₀ j))*(z j-z i)^d=
      (t₀ i-t₀ j)*(row t₀ z co i j+eps*row t₀ z co j i)

theorem TangentGraph.cost (G:TangentGraph d t₀ z)
    (O:2<p) (T:d≤p) (S:0<s) (U:s<p)
    (B:(n+s+d)*(s+d)+L+s*(d*d)<Fintype.card I)
    (N:P.natDegree≤n) (D:∀j<s,(g j).natDegree≤n+(s-j))
    (W:∀i,P.eval (t₀ i)*z i^s=∑j∈range s,(g j).eval (t₀ i)*z i^j):
    ∃V:(ZMod p)[X],V.natDegree≤n+1 ∧
      L<(univ.filter fun i=>V.eval (t₀ i)=P.eval (t₀ i)*z i).card:=by
  obtain ⟨u,F₁,F₂,A,E⟩:=choose_weights t₀ z G.co B
  have two:(2:K)≠0:=by
    have H:¬p∣2:=fun L=>O.not_ge (Nat.le_of_dvd (by decide) L)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp H
  have J:=A.empty (by omega:d≤n+s+d) G.co
  have M:=E.empty t₀
  have X₁:=J.mix M G.eps
  have Y₁:=M.mix J G.eps
  have Z:∀a<s,∀b<s,delta (cross (moment t₀ z u) (moment t₀ z u)) d a b=0:=
    fun a X b Y=>vanish_delta A (G.small.trans (by omega)) G.nz two G.symm X₁ Y₁ X Y
  have C:=A.recurrence (N.trans (by omega)) (fun j J=>(D j J).trans (by omega)) W
  have Y:moment t₀ z u 0≠0:=by
    obtain ⟨i,X⟩:=F₁
    exact fun L=>moment_nz G.inj z X (by rw [L,eval_zero])
  obtain ⟨V,Y₂,K₁⟩:=finite_curve S U T N D C Y Z
  refine ⟨V,Y₂,(F₂.support G.inj F₁).trans_le (card_le_card ?_)⟩
  intro i R
  simp only [mem_filter] at R
  exact mem_filter.mpr ⟨mem_univ _,K₁ _ _ (moment_nz G.inj z R.2)
    (W i) (fun j _=>moment_at u z i j)⟩

end
end Torus.OrbitRay
