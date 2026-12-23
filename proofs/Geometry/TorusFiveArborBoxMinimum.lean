import TorusFiveArborBoxFactor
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

def Minimal (m n:ℕ):Prop:=
  ∀p∈m.primeFactors,n.factorization p=heightIndex p (m.factorization p)

theorem at_minimum (hm:0<m) (hn:0<n) (D:Minimal m n)
    (H:Cap m n f) (size:Fintype.card ι=2*m):Separates m f univ:=by
  intro p P
  have hp:=Nat.prime_of_mem_primeFactors P
  let :Fact p.Prime:=⟨hp⟩
  let a:=m.factorization p
  let M:=ordCompl[p] m
  let N:=ordCompl[p] n
  have eq:M*p^a=m:=Nat.div_mul_cancel (Nat.ordProj_dvd m p)
  have he:N*p^heightIndex p a=n:=by
    unfold a
    rw [←D p P]
    exact Nat.div_mul_cancel (Nat.ordProj_dvd n p)
  have co:(M*N).Coprime p:=
    ((Nat.coprime_ordCompl hp hm.ne').symm).mul_left ((Nat.coprime_ordCompl hp hn.ne').symm)
  have ha:0<a:=hp.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors P)
  have K:=separated_factor (f:=f) ha (Nat.ordCompl_pos p hm.ne') co
    (by rwa [eq,he]) (by rwa [eq])
  rwa [eq] at K

theorem two_test (hm:0<m) (H:Cap m n f) (size:Fintype.card ι=2*m):
    AffineTest m 2 f univ:=by
  have K:safe m n f univ:=fun i _ j _ l _=>H i j l
  exact K.fullTest hm (by rw [card_univ,size,mul_comm])

#print axioms at_minimum

end Box

end Torus.Projection
