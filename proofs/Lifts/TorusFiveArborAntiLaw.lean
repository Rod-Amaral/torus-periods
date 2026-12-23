import TorusFiveArborAntiPower
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

open Torus.Mirror Torus.Mirror.Spin Torus.TwoRows
variable {e h:ZMod p→ι}

open Torus.Mirror.Spin.Mixing
variable {S T:Finset (ZMod p)} {c₀ l₀:ℕ}

def Integral (m p:ℕ):Prop:=
  ∀(α:Type) [Fintype α] (n:ℕ),0<n → ∀g:α→Point,Whole p m n g → p∣(support p (p^2) g).card

def Coherent (m p:ℕ) [Fact p.Prime]:Prop:=
  ∀(α:Type) [Fintype α] (n:ℕ),0<n → ∀g:α→Point,Whole p m n g → Uniform p g

theorem Coherent.integral (H:Coherent m p):Integral m p:=by
  intro α I n N g G
  rw [(H α n N g G).count]
  exact dvd_mul_right _ _

theorem counter (M:2*m≤p) (H:1<m.primeFactors.card):
    ∃f:Opposite.Item m p→Point,Whole p m (m^(m+2*p)) f ∧
      (support p (p^2) f).card=2*(m*p)-1:=by
  obtain ⟨q,a,r,Q,A,_,C,E,J⟩:=Cycle.Pattern.take_prime (m:=m) (by omega)
  have B:1<r:=Nat.nonempty_primeFactors.mp (card_pos.mp (by omega))
  exact Opposite.example_cap (Nat.one_lt_pow A.ne' Q.one_lt) B C E.symm M

theorem Integral.factors (B:1<m) (M:2*m≤p) (P:Integral m p):m.primeFactors.card≤1:=by
  by_contra! R
  obtain ⟨f,H,K⟩:=counter M R
  have E:=P _ _ (Nat.pow_pos (by omega)) f H
  rw [K] at E
  exact Opposite.not_multiple B E

omit [Fact p.Prime] in
theorem large (B:1<m) (P:Big m p):2*m≤p:=by
  obtain ⟨_,k,_,_,U⟩:=P
  have D:2*m≤(2*m)^2:=by nlinarith
  have R:=Nat.le_mul_of_pos_left ((2*m)^2) (show 0<2*k^3+9+4*(2*m) by omega)
  omega

theorem all_heights (B:1<m) (P:Big m p):
    (Integral m p ↔ m.primeFactors.card≤1) ∧ (Coherent m p ↔ m.primeFactors.card≤1):=by
  have A:Integral m p → m.primeFactors.card≤1:=Integral.factors B (large B P)
  have C:m.primeFactors.card≤1 → Coherent m p:=fun D _ _ _ N _ G=>G.single B N D P
  exact ⟨⟨A,fun D=>(C D).integral⟩,⟨fun K=>A K.integral,C⟩⟩

#print axioms counter
#print axioms all_heights

end Torus.Projection.Box.Copies.Secant
