import TorusFiveEnvNeed
namespace Torus.Pencil.Fuse.Envelope
open Finset

variable {i j k v w r:K} {a b c:Letter} {M:Map'} {C:K→ℕ}

open Torus.Tree
variable {p q:ℤ} {z:ℕ→ℤ} {h l m u t:K} {x y:ℕ}

def lastSet (z:ℕ→ℤ) (h i:K) (p:ℤ) (j u:K):Finset K:=
   univ.filter (fun k:K=>z (addr h i j k) ≡ p+729*u.val [ZMOD 2187])
def matrix (z:ℕ→ℤ) (h i:K) (p:ℤ) : Map':=fun j u=>#(lastSet z h i p j u)
def stem (h i:K) := addr h i 0 0
def exterior (h i:K) := (range 81).filter (fun y:ℕ=>¬(y:ℤ) ≡ stem h i [ZMOD 9])
def used (z:ℕ→ℤ) (h i:K) (p:ℤ) (r:K) :=
   ∑y∈exterior h i,wt 4 4 r ((y:ℤ)-stem h i) (z y-p)
def room (z:ℕ→ℤ) (h i:K) (p:ℤ) (r:K) := (27-used z h i p r)/9

theorem member (t:k∈lastSet z h i p j u) :
    ∃n:ℤ,z (addr h i j k)=p+729*u.val+2187*n:=by
  obtain ⟨n,g⟩:=Int.modEq_iff_dvd.mp (mem_filter.mp t).2.symm
  exact ⟨n,by linear_combination g⟩

theorem base (h i j k:K) : (addr h i j k:ℤ) ≡ stem h i [ZMOD 9]:=by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-((j.val:ℤ)+3*k.val),?_⟩
  simp only [stem,addr,put,ZMod.val_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero];ring

theorem low (H:k∈lastSet z h i p j u) :
    z (addr h i j k) ≡ p [ZMOD 729]:=by
  obtain ⟨n,g⟩:=member H
  exact Int.modEq_iff_dvd.mpr ⟨-((u.val:ℤ)+3*n),by rw [g];ring⟩

theorem off_cost (H:k∈lastSet z h i p j u) (Y:y∈exterior h i) (r:K):
    wt 4 4 r ((y:ℤ)-stem h i) (z y-p)≤power z (addr h i j k) y 4 r:=by
  have E: ((y:ℤ)-stem h i) ≡ (y:ℤ)-addr h i j k [ZMOD 9]:=
    (Int.ModEq.refl _).sub (base h i j k).symm
  have F:(z y-p) ≡ z y-z (addr h i j k) [ZMOD 729]:=(Int.ModEq.refl _).sub (low H).symm
  unfold power wt
  apply sum_le_sum
  intro d hd
  split
  next v=>
    have lim:d<2:=by
      by_contra! n
      apply (mem_filter.mp Y).2
      exact (Int.modEq_iff_dvd.mpr ((pow_dvd_pow (3:ℤ) n).trans v.1.1)).symm
    have X:Exact 3 d ((y:ℤ)-addr h i j k):=by
      have P:=E.of_dvd (show (3:ℤ)^d∣9 from pow_dvd_pow _ lim.le)
      have Q:=E.of_dvd (show (3:ℤ)^(d+1)∣9 from pow_dvd_pow _ lim)
      exact ⟨P.dvd_iff.mp v.1.1,fun t=>v.1.2 (Q.dvd_iff.mpr t)⟩
    have Z:=E.mul_left (r.val:ℤ)
    have L:((3:ℤ)^4*r.val*((y:ℤ)-stem h i)) ≡
          3^4*r.val*((y:ℤ)-addr h i j k) [ZMOD 729]:=by
      rw [mul_assoc,mul_assoc]
      exact (show _ ≡ _ [ZMOD (3:ℤ)^4*9] from Z.mul_left')
    have A:matchAt 3 4 d r ((y:ℤ)-addr h i j k) (z y-z (addr h i j k)):=by
      have p:(3:ℤ)^(d+1+4)∣729:=pow_dvd_pow (3:ℤ) (show d+1+4≤6 by omega)
      exact (F.symm.of_dvd p).trans (v.2.trans (L.of_dvd p))
    rw [ite_eq_left ⟨X,A⟩]
  exact Nat.zero_le _

#print axioms off_cost

end Torus.Pencil.Fuse.Envelope
