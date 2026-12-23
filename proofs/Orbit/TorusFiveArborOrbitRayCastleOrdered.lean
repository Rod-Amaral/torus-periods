import TorusFiveArborOrbitRayCastlePacket
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}


def width (r:ℕ) (S:Finset ℕ):=∏q∈S,ordProj[q] r
def prior (r q:ℕ):=width r (r.primeFactors.filter (·<q))

def Fits (r p d t:ℕ):Prop :=
  ∀q∈r.primeFactors,129*(d/ordCompl[q] r+8*ordProj[q] r)+257≤p ∧
    t*prior r q≤q^Nat.clog q (p+1-d/ordCompl[q] r)

theorem width_pos (r:ℕ) (S:Finset ℕ):0<width r S:=
  prod_pos fun i _=>Nat.ordProj_pos r i

theorem width_sub {S U:Finset ℕ} (H:S⊆U):width r S≤width r U:=by
  exact Nat.le_of_dvd (width_pos _ _) (Finset.prod_dvd_prod_of_subset _ _ _ H)

theorem ordered (P:p.Prime) (R:0<r) (T:2≤t) (F:Fits r p d t)
    (S:Finset ℕ) (H:S⊆r.primeFactors):
    Packet r p d (width r S) t:=by
  induction S using Finset.induction_on_max with
  | empty=>simpa [width] using unit_packet r p d t
  | insert q S lt ih=>
    have W:q∈r.primeFactors:=H (mem_insert_self ..)
    have U:S⊆r.primeFactors:=(subset_insert ..).trans H
    obtain ⟨Q,D,_⟩:=Nat.mem_primeFactors.mp W
    have X:q∉S:=fun J=>(lt _ J).false
    have B:S⊆r.primeFactors.filter (·<q):=
      fun i hi=>mem_filter.mpr ⟨U hi,lt i hi⟩
    have Y:width r S≤prior r q:=width_sub B
    have Z:=Nat.le_mul_of_pos_right t (width_pos r S)
    have K:=prime_packet Q (Q.factorization_pos_of_dvd R.ne' D) P R (Nat.ordProj_dvd r q)
      (F _ W).1 (T.trans Z) ((Nat.mul_le_mul_left t Y).trans (F _ W).2)
    have C:(width r S).Coprime q:=by
      unfold width
      apply prod_induction _ (fun x:ℕ=>x.Coprime q) (fun _ _ h g=>h.mul_left g)
        (Nat.coprime_one_left _)
      intro i hi
      have I:=(Nat.mem_primeFactors.mp (U hi)).1
      exact ((Nat.coprime_primes I Q).mpr (lt i hi).ne).pow_left _
    rw [show width r (insert q S)=width r S*ordProj[q] r by rw [width,prod_insert X,mul_comm];rfl]
    exact (ih U).extend (C.pow_right _) K

theorem reserve_of_fits (P:p.Prime) (R:0<r) (T:2≤t) (F:Fits r p d t):Reserve r p d t:=by
  have B:=ordered P R T F r.primeFactors (by exact le_refl _)
  have D:width r r.primeFactors=r:=(Nat.prod_primeFactors_pow_factorization R.ne').symm
  rw [D] at B
  exact B
end Torus.High
