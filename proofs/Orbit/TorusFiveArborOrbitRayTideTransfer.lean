import TorusFiveArborOrbitRayTideSparse
namespace Torus.Duplex.Ridge.Tide
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {S T:Finset (G q)} {u v:Pt q→ℤ}


variable {B:Finset (G q)} {V:Finset (Pt q)}

theorem power_bound {W:Type} [Group W] [Fintype W] [DecidableEq W] {Y Z:Finset W}
    (L:Large Y Z K) (k:ℕ):(Z^k).card≤K^(65*k)*Y.card:=by
  let f (i:DecidableEq W):ℕ:=by letI:=i;exact (Z^k).card
  change f inferInstance≤_
  rw [show (inferInstance:DecidableEq W)=Classical.typeDecidableEq W from Subsingleton.elim _ _]
  exact L.bound k

theorem sparse.stable (H:sparse S) (L:∀g∈B,act g p=p):
    ∑g∈B,count (derived S) g≤(derived S).card*(2*S.card):=by
  let T:=derived S
  let W:=fun y:G q=>sends T (act y⁻¹ p) p
  let U:=T.sigma W
  have E:∑g∈B,count T g=((T×ˢT).filter (fun t=>t.1/t.2∈B)).card:=by
    refine Eq.trans ?_ (sum_card_fiberwise_eq_card_filter (T×ˢT) B (fun t=>t.1/t.2))
    apply sum_congr rfl
    intro g _
    apply congrArg card
    ext ⟨x,y⟩
    rw [rep,mem_filter,mem_product]
    exact and_assoc.symm
  rw [E]
  apply le_trans (b:=U.card)
  · apply card_le_card_of_injOn (fun t:G q×G q=>⟨t.2,t.1⟩)
    · rintro ⟨x,y⟩ J
      obtain ⟨C,M⟩:=mem_filter.mp J
      obtain ⟨X,Y⟩:=mem_product.mp C
      have E:=L (x/y) M
      rw [div_eq_mul_inv,act_mul] at E
      exact mem_sigma.mpr ⟨Y,mem_filter.mpr ⟨X,E⟩⟩
    rintro ⟨a,b⟩ _ ⟨c,d⟩ _ E
    cases E
    rfl
  rw [show U=T.sigma W by rfl,card_sigma,←smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun y _=>H.limited _ _)

set_option exponentiation.threshold 650000 in
theorem moving (H:sparse S) (J:thin S) (L:Large (derived S) B K)
    (Q:K^30000<q) (D:16≤d) (E:d≤K) (M:q≤d*S.card) (C:2≤S.card):
    ∀p,∃g∈B,act g p≠p:=by
  intro p
  by_contra! R
  have P:0<(derived S).card:=by
    have :=J.dense C
    nlinarith
  have X:(derived S).card≤K^41*(2*S.card):=by
    apply Nat.le_of_mul_le_mul_left _ P
    rw [←sq,mul_left_comm]
    exact L.many.trans (Nat.mul_le_mul_left _ (H.stable R))
  have V:S.card≤8*K^41:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<S.card by omega)
    rw [←sq]
    exact (J.dense C).trans ((Nat.mul_le_mul_left _ X).trans (le_of_eq (by ring)))
  have F₁:q≤K*(K*K^41):=M.trans
    (Nat.mul_le_mul E (V.trans (Nat.mul_le_mul_right _ (by omega))))
  apply Q.not_ge
  rw [←pow_succ',←pow_succ'] at F₁
  exact F₁.trans (Nat.pow_le_pow_right (by omega) (by decide))

set_option exponentiation.threshold 650000 in
theorem incidence (D:16≤d) (Q:d^600000≤q) (M:q≤d*S.card) (U:S.card≤q)
    (H:sparse S) (J:thin S) (C:V.card≤q)
    (L:∀g∈S,(hits V g).card≤2):d*V.card<q:=by
  by_contra! R
  let K:=d^18
  have E:d≤K:=Nat.le_self_pow (by decide) _
  have P:0<d:=by omega
  have A:K^30000<q:=by
    unfold K
    rw [←pow_mul]
    exact (Nat.pow_lt_pow_right (by omega:1<d) (by decide:18*30000<600000)).trans_le Q
  have X:d^6≤q:=(Nat.pow_le_pow_right P (by decide:6≤600000)).trans Q
  have Y:2≤S.card:=by have :=large_size D M X;nlinarith
  have B:0<(derived S).card:=by have :=J.dense Y;nlinarith
  have Z:(derived S).card^3≤K*energy (derived S):=by
    have V:=(Nat.pow_le_pow_left (sloping S) 3)
    rw [←pow_mul] at V
    exact V.trans (compressed D X R C M J L)
  obtain ⟨T,T₀⟩:=extract (derived S) B (by omega) (reversed S) Z
  have T₁:q^2≤K*(derived S).card:=by
    have W:=(Nat.pow_le_pow_left M 2)
    rw [mul_pow] at W
    have L:4*d^2≤K:=by
      have G:4≤d^16:=(show 4≤d by omega).trans (Nat.le_self_pow (by decide) _)
      exact (Nat.mul_le_mul_right _ G).trans (le_of_eq (by unfold K;ring))
    exact W.trans ((Nat.mul_le_mul_left _ (J.dense Y)).trans
      (by rw [←mul_assoc,mul_comm (d^2)];exact Nat.mul_le_mul_right _ L))
  have T₂:q^2≤K^42*T.card:=T₁.trans ((Nat.mul_le_mul_left _ T₀.size).trans (le_of_eq (by ring)))
  exact Brook.impossible (B:=T) (K:=K) ⟨by omega,A,T₀.one,T₀.inv,T₂,
    moving H J T₀ A D E M Y,fun k=>(power_bound T₀ k).trans
      (Nat.mul_le_mul_left _ ((sloping S).trans (Nat.pow_le_pow_left U 2)))⟩

end
end Torus.Duplex.Ridge.Tide
