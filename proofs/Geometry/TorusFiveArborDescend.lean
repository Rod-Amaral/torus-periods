import TorusFiveArborAccount
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

def next (a:ℕ) (z:ℕ→ℤ) (C:Policy p) (i:ZMod p) : Policy p :=
  fun x d r=>(C (put i x) d r-cross a d r z i x)/p

variable {C:Policy p}

theorem Account.share (H:Account p (a+1) b k z C) (L:Lip p z)
    (hx:x<p^a) (mer:(d,r)∈Allowed p (b+1)) (i:ZMod p) :
    cross a d r z i x+p*next a z C i x d r ≤ C (put i x) d r:=by
  have P:=(H.valid (put_lt i hx) mer).1
  rw [load_step L] at P
  have Q:=Nat.mul_div_le (C (put i x) d r-cross a d r z i x) p
  unfold next
  omega

theorem Account.descend (H:Account p (a+1) b k z C) (L:Lip p z) (ha:0<a) (i:ZMod p):
    Account p a b k (child z i) (next a z C i):=by
  refine ⟨?_,?_,?_⟩
  · intro d x y D r
    have V:(p:ℤ)^d∣z (put i y)-z (put i x):=by
      rw [dy L];exact dvd_mul_of_dvd_right D _
    unfold next
    rw [H.local_eq V,identical_cross L D]
  · intro x hx d r mer
    obtain ⟨g,f⟩:=H.valid (put_lt i hx) mer
    rw [load_step L] at g
    constructor
    · unfold next
      exact (Nat.le_div_iff_mul_le (prime p).pos).mpr (by rw [mul_comm];omega)
    apply Nat.le_of_mul_le_mul_left _ (prime p).pos
    rw [Nat.add_sub_cancel] at f
    have q:=H.share L hx mer i
    rw [←pow_succ',Nat.sub_add_cancel ha]
    omega
  intro x hx
  have bound:=calc
    (p-1)*p^a+p*(∑w∈Allowed p (b+1),next a z C i x w.1 w.2)
      ≤ (∑w∈Allowed p (b+1),cross a w.1 w.2 z i x)+
        p*(∑w∈Allowed p (b+1),next a z C i x w.1 w.2):=
          Nat.add_le_add_right (crossing z i a b x) _
    _ ≤ ∑w∈Allowed p (b+1),C (put i x) w.1 w.2:=by
      rw [mul_sum,←sum_add_distrib]
      exact sum_le_sum (fun w h=>H.share L hx h i)
    _ ≤ ((a+1)*(p-1)+k)*p^a:=H.total (put_lt i hx)
  rw [show ((a+1)*(p-1)+k)*p^a=(p-1)*p^a+p*((a*(p-1)+k)*p^(a-1)) from by
    rw [show p^a=p*p^(a-1) by rw [←pow_succ',Nat.sub_add_cancel ha]]
    ring] at bound
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left bound) (prime p).pos

#print axioms Account.descend

end Torus.Pencil.Arbor
