import TorusFiveArborBoxShrink
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

variable [Fintype ι]

theorem except_one (hr:1<r) (hp:p.Prime) (ha:0<a) (co:r.Coprime p)
    (hn:0<n) (D:OtherMin (p^a*r) n r)
    (H:Cap (p^a*r) n f) (size:Fintype.card ι=2*(p^a*r)):
    ∃W:Finset ι,AffineTest (p^a*r) 1 f W ∧ AffineTest (p^a*r) 1 f (univ \ W):=by
  have K:0<r:=by omega
  have N:=Nat.mul_pos (Nat.pow_pos hp.pos (n:=a)) K
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih=>
    by_cases V:∀i j,label f p i=label f p j
    · obtain ⟨b,rfl⟩:=required K hp ha co hn H size
      have B:0<b:=Nat.pos_of_mul_pos_left hn
      have L:b<p*b:=by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt B
      obtain ⟨x⟩:=Fintype.card_pos_iff.mp (by rw [size];omega:0<Fintype.card ι)
      obtain ⟨g,G⟩:=shrink hp x V
      obtain ⟨W,A,C⟩:=ih b L B (D.down hp B co) (G.down H)
      exact ⟨W,G.test A,G.test C⟩
    push Not at V
    obtain ⟨i,j,E⟩:=V
    obtain ⟨W,_,A,C⟩:=extract hr hp N rfl (co.symm.pow_left a)
      (two_test N H size) (partial_of N hn D H size) (mem_univ i) (mem_univ j) E
    exact ⟨W,A,C⟩

/-- All other prime powers have their individually minimal full heights.
    The exponent of p in the height is unrestricted. -/
theorem one_free_prime (hr:1<r) (hp:p.Prime) (ha:0<a) (co:r.Coprime p)
    (hn:0<n) (D:OtherMin (p^a*r) n r)
    (H:Cap (p^a*r) n f) (size:Fintype.card ι=2*(p^a*r)):
    ∃W:Finset ι,Sheet (p^a*r) f W ∧ Sheet (p^a*r) f (univ \ W) ∧ W.card=p^a*r ∧
      (univ \ W).card=p^a*r:=by
  have N:=Nat.mul_pos (Nat.pow_pos hp.pos (n:=a)) (show 0<r by omega)
  obtain ⟨W,A,C⟩:=except_one hr hp ha co hn D H size
  have B:Sheet (p^a*r) f W:=(all_choices N).mp A
  have U:Sheet (p^a*r) f (univ \ W):=(all_choices N).mp C
  exact ⟨W,B,U,B.count N,U.count N⟩

#print axioms one_free_prime

end Box

end Torus.Projection
