import TorusFiveArborBranchFee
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

open Torus.Mirror.Spin.Mixing.Branch
variable [Fintype ι]

theorem Whole.concentrate (G:Whole p (m*r) (q^b*s) f)
    (C:(m*q^b).Coprime (r*s)) (Q:q.Prime) (M:0<m) (D:q∣m)
    (Z:0<r) (V₁:0<s) (P:charge (m*fee r s)≤p):Uniform p f:=by
  have E:=Nat.mul_pos M Z
  have B:2<p:=by have:=(enough_fee (Nat.mul_pos M (fee_pos Z s)) P r).1;omega
  apply G.combine E B
  intro i j z A B L R
  have H:Cap (p*(m*r)) (p^2*(q^b*s)) f:=by rw [mul_comm p,mul_comm (p^2)];exact G.cap
  choose e I U₁ using L.get
  choose h J T₁ using R.get
  have F₁:=(G.co.mul_right (G.co.pow_right 2)).symm
  exact clean C (L.arc (G.section_at E i).2) (R.arc (G.section_at E j).2) Q M D Z V₁
    (common_cell I) (common_cell J) P (legal F₁ H (fun x _=>U₁ x) (fun x _=>T₁ x))
    (legal F₁ H (fun x _=>T₁ x) (fun x _=>U₁ x))

open scoped Nat

theorem Whole.remove_one (G:Whole p (q^a*r) n f)
    (Q:q.Prime) (A:0<a) (C:q.Coprime r) (Z:0<r) (N:0<n)
    (P:charge (q^a*fee r n)≤p):Uniform p f:=by
    have B:fee r n=fee r (ordCompl[q] n):=by
      unfold fee slots
      congr 1
      apply prod_congr rfl
      intro t I
      have T:t≠q:=by
        intro E
        subst t
        exact Q.coprime_iff_not_dvd.mp C (Nat.mem_primeFactors.mp I).2.1
      rw [Nat.factorization_ordCompl,Finsupp.erase_ne T]
    obtain ⟨K,L⟩:=Branch.divide Q C N a
    rw [B] at P
    rw [←L] at G
    exact G.concentrate K Q (Nat.pow_pos Q.pos) (dvd_pow_self _ A.ne') Z
      (Nat.ordCompl_pos q N.ne') P

#print axioms Whole.remove_one

end Torus.Projection.Box.Copies.Secant
