import TorusFiveArborBoxExtract
import TorusFiveArborTiltMissing
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

open Pencil
open scoped Nat
variable [Fintype ι]

def OtherMin (m n r:ℕ):Prop:=
  ∀q∈r.primeFactors,q∈m.primeFactors ∧ n.factorization q=heightIndex q (m.factorization q)

theorem partial_of (hm:0<m) (hn:0<n) (D:OtherMin m n r)
    (H:Cap m n f) (size:Fintype.card ι=2*m):Partial m r f univ:=by
  intro p Q
  have P:=(D p Q).1
  have hp:=Nat.prime_of_mem_primeFactors P
  let :Fact p.Prime:=⟨hp⟩
  let a:=m.factorization p
  let M:=ordCompl[p] m
  let N:=ordCompl[p] n
  have eq:M*p^a=m:=Nat.div_mul_cancel (Nat.ordProj_dvd m p)
  have he:N*p^heightIndex p a=n:=by
    unfold a
    rw [←(D p Q).2]
    exact Nat.div_mul_cancel (Nat.ordProj_dvd n p)
  have co:(M*N).Coprime p:=
    ((Nat.coprime_ordCompl hp hm.ne').symm).mul_left ((Nat.coprime_ordCompl hp hn.ne').symm)
  have ha:0<a:=hp.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors P)
  have K:=separated_factor (f:=f) ha (Nat.ordCompl_pos p hm.ne') co
    (by rwa [eq,he]) (by rwa [eq])
  rwa [eq] at K


theorem required (hr:0<r) (hp:p.Prime) (ha:0<a) (co:r.Coprime p)
    (hn:0<n) (H:Cap (p^a*r) n f) (size:Fintype.card ι=2*(p^a*r)):p∣n:=by
  let :Fact p.Prime:=⟨hp⟩
  have K:exactFormula (p^a)∣n:=by
    by_contra e
    have B:=missingBlock hp ha hr co hn e
    have L:2*(p^a*r)≤tau (p^a*r) n:=by
      let g:=(Fintype.equivFinOfCardEq size).symm
      exact le_tau (Nat.mul_pos (Nat.pow_pos hp.pos) hr) ⟨f ∘ g,
        fun _ _ _ a b c=>H _ _ _ (g.injective.ne a) (g.injective.ne b) (g.injective.ne c)⟩
    rw [mul_comm r (p^a)] at B
    omega
  exact (Nat.dvd_of_factorization_pos (show (exactFormula (p^a)).factorization p≠0
    from (ha.trans_le (index_le p ha)).ne')).trans K

#print axioms partial_of
#print axioms required

end Box

end Torus.Projection
