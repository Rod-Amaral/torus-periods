import TorusFiveWingMono
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def outside (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (r:K) :=
   ∑y∈exterior h i,wt 4 d r ((y:ℤ)-stem h i) (z y-p)
def left (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (r:K) :=
   (27-outside z h i p d r)/9
def flow (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) := outside z h i p (d-1) 0

theorem distribute {X Y:ℤ} {s:ℕ} (h:Exact 3 s X) (pos:0<d)
    (Q:matchAt 3 (d-1) s 0 X Y) : ∃r:K,matchAt 3 d s r X Y:=by
  have E:(3:ℤ)^(s+d)∣Y:=by
    simp only [matchAt,Nat.cast_ofNat,ZMod.val_zero,Nat.cast_zero,mul_zero,zero_mul,
      show s+1+(d-1)=s+d by omega,Int.modEq_zero_iff_dvd] at Q
    exact Q
  obtain ⟨x,H⟩:=h.1
  obtain ⟨y,F⟩:=E
  have nz:(x:K)≠0:=by
    intro ne
    apply h.2
    rw [H,pow_succ]
    exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp ne)
  let r:K:=(y:K)/x
  have V:y ≡ r.val*x [ZMOD (3:ℤ)] := by
    rw [show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff]
    simp [r,div_mul_cancel₀ _ nz]
  refine ⟨r,?_⟩
  unfold matchAt
  rw [H,F,show s+1+d=s+d+1 by omega,pow_succ]
  simp only [Nat.cast_ofNat]
  rw [show (3:ℤ)^d*r.val*(3^s*x)=3^(s+d)*(r.val*x) by rw [pow_add];ring]
  exact V.mul_left'

theorem split_weight (X Y:ℤ) (pos:0<d):
    wt 4 (d-1) (0:K) X Y ≤ wt 4 d (1:K) X Y + wt 4 d (2:K) X Y + wt 4 d (0:K) X Y:=by
  unfold wt
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro s _
  split
  next v=>
    obtain ⟨r,g⟩:=distribute v.1 pos v.2
    have U:Exact 3 s X ∧ matchAt 3 d s r X Y:=⟨v.1,g⟩
    rcases digits r with rfl|rfl|rfl <;> rw [ite_eq_left U] <;> omega
  exact Nat.zero_le _

theorem distribute_sum (z:ℕ→ℤ) (h i:K) (p:ℤ) (pos:0<d):
    flow z h i p d ≤ outside z h i p d 1 + outside z h i p d 2 + outside z h i p d 0:=by
  unfold flow outside
  rw [←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun _ _=>split_weight _ _ pos)

theorem agree (z:ℕ→ℤ) (h i:K) (d:ℕ) (E:p ≡ q [ZMOD (3:ℤ)^(d+2)]) (r:K):
    outside z h i p d r ≤ outside z h i q d r:=by
  apply sum_le_sum
  intro v hv
  unfold wt
  apply sum_le_sum
  intro s _
  split
  next g=>
    have lim:s<2:=by
      by_contra! n
      apply (mem_filter.mp hv).2
      exact (Int.modEq_iff_dvd.mpr ((pow_dvd_pow (3:ℤ) n).trans g.1.1)).symm
    have H:matchAt 3 d s r ((v:ℤ)-stem h i) (z v-q):=by
      have W:=((Int.ModEq.refl (z v)).sub E.symm).of_dvd
        (pow_dvd_pow (3:ℤ) (show s+1+d≤d+2 by omega))
      exact W.trans g.2
    rw [ite_eq_left ⟨g.1,H⟩]
  exact Nat.zero_le _

theorem next_flow (z:ℕ→ℤ) (h i:K) (d:ℕ) (E:p ≡ q [ZMOD (3:ℤ)^(d+2)]):
    outside z h i p d 0 ≤ flow z h i q (d+1):=agree _ _ _ _ E _

#print axioms distribute_sum

end Torus.Pencil.Fuse.Wing
