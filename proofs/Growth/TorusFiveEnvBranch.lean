import TorusFiveEnvLearn
namespace Torus.Pencil.Fuse.Envelope
open Finset

variable {i j k v w r:K} {a b c:Letter} {M:Map'} {C:K→ℕ}

open Torus.Tree
variable {p q:ℤ} {z:ℕ→ℤ} {h l m u t:K} {x y:ℕ}

def branch (h i j:K) := addr h i j 0
def other (h i j:K) := (range 81).filter (fun y:ℕ=>¬(y:ℤ) ≡ branch h i j [ZMOD 27])
def debit (z:ℕ→ℤ) (h i:K) (p:ℤ) (j r:K) :=
   ∑y∈other h i j,wt 4 3 r ((y:ℤ)-branch h i j) (z y-p)
def free (z:ℕ→ℤ) (h i:K) (p:ℤ) (j:K):=
   (if debit z h i p j 1=0 then 1 else 0)+(if debit z h i p j 2=0 then 1 else 0)

theorem at_branch (h i j k:K) : (addr h i j k:ℤ) ≡ branch h i j [ZMOD 27]:=by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(k.val:ℤ),?_⟩
  simp only [branch,addr,put,ZMod.val_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero];ring

theorem branch_cost (H:k∈lastSet z h i p j u) (Y:y∈other h i j) (r:K):
    wt 4 3 r ((y:ℤ)-branch h i j) (z y-p)≤power z (addr h i j k) y 3 r:=by
  have E: ((y:ℤ)-branch h i j) ≡ (y:ℤ)-addr h i j k [ZMOD 27]:=
    (Int.ModEq.refl _).sub (at_branch h i j k).symm
  have F:(z y-p) ≡ z y-z (addr h i j k) [ZMOD 729]:=(Int.ModEq.refl _).sub (low H).symm
  unfold power wt
  apply sum_le_sum
  intro d hd
  split
  next v=>
    have lim:d<3:=by
      by_contra! n
      apply (mem_filter.mp Y).2
      exact (Int.modEq_iff_dvd.mpr ((pow_dvd_pow (3:ℤ) n).trans v.1.1)).symm
    have X:Exact 3 d ((y:ℤ)-addr h i j k):=by
      have P:=E.of_dvd (show (3:ℤ)^d∣27 from pow_dvd_pow _ lim.le)
      have Q:=E.of_dvd (show (3:ℤ)^(d+1)∣27 from pow_dvd_pow _ lim)
      exact ⟨P.dvd_iff.mp v.1.1,fun t=>v.1.2 (Q.dvd_iff.mpr t)⟩
    have Z:=E.mul_left (r.val:ℤ)
    have L:((3:ℤ)^3*r.val*((y:ℤ)-branch h i j)) ≡
          3^3*r.val*((y:ℤ)-addr h i j k) [ZMOD 729]:=by
      rw [mul_assoc,mul_assoc]
      exact (show _ ≡ _ [ZMOD (3:ℤ)^3*27] from Z.mul_left')
    have A:matchAt 3 3 d r ((y:ℤ)-addr h i j k) (z y-z (addr h i j k)):=by
      have p:(3:ℤ)^(d+1+3)∣729:=pow_dvd_pow (3:ℤ) (show d+1+3≤6 by omega)
      exact (F.symm.of_dvd p).trans (v.2.trans (L.of_dvd p))
    rw [ite_eq_left ⟨X,A⟩]
  exact Nat.zero_le _


theorem clear (cap:FitsSlots 3 4 4 z) (H:k∈lastSet z h i p j u)
    (Q:edge z h i j k l 3 r) (n:r≠0) : debit z h i p j r=0:=by
  apply sum_eq_zero
  intro y Y
  have E:y≠addr h i j l:=by
    rintro rfl
    exact (mem_filter.mp Y).2 (at_branch h i j l)
  have V:=exclude cap (lt h i j k) (lt h i j l) Q (by decide) (Or.inl n)
    (mem_range.mp (mem_filter.mp Y).1) E
  exact Nat.eq_zero_of_le_zero ((branch_cost H Y r).trans V.le)

#print axioms clear

end Torus.Pencil.Fuse.Envelope
