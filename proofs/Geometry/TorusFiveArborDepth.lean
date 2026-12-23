import TorusFiveArborFinish
import TorusFiveArborCarry
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

variable {R:K→ℕ}

/-- The same table prices an arbitrary number of remaining output digits. -/
theorem depth {p:ℤ} {d:ℕ} {R:K→ℕ} (cap:Plan z B C) (pos:0<d) (g:d≤B)
    (H:Cells (arr z h i p d) R) (V:ActiveAt z h i p d):
    paid z C p d+flow z h i p d+9*Price R≤297:=by
  by_cases e:d=B
  · subst d;exact finish cap pos H V
  obtain ⟨u,T,U⟩:=defer cap g H V
  obtain ⟨S,P⟩:=gather cap h i (addDigit p d u) g
  have E:=depth cap (by omega : 0<d+1) (by omega) P T
  have J:=U S P
  have L:=next_flow z h i d (keep p d u)
  have W:=distribute_sum z h i p pos
  have A:=creditAt cap g V 1 (.inl (by decide))
  have D:=creditAt cap g V 2 (.inl (by decide))
  have F:=credit_for (R:=R) (x:=roomAt z C h i p d 1) (y:=roomAt z C h i p d 2)
    H.rows (roomAt_le _ _ _ _ _ _ _) (roomAt_le _ _ _ _ _ _ _)
  rw [←pay_same z C ((keep p d u).of_dvd (pow_dvd_pow _ (show d+1≤d+2 by omega))),pay_next] at E
  omega
termination_by B-d
decreasing_by omega

theorem after (cap:Plan z B C) (g:d<B) (H:Cells (arr z h i p d) R) (V:ActiveAt z h i p d):
    paid z C p (d+1)+outside z h i p d 0+
      9*Demand R (roomAt z C h i p d 1) (roomAt z C h i p d 2)≤297:=by
  obtain ⟨u,T,U⟩:=defer cap g.le H V
  obtain ⟨S,P⟩:=gather cap h i (addDigit p d u) g.le
  have E:=depth cap (by omega : 0<d+1) g P T
  have J:=U S P
  have L:=next_flow z h i d (keep p d u)
  rw [←pay_same z C ((keep p d u).of_dvd (pow_dvd_pow _ (show d+1≤d+2 by omega)))] at E
  omega

#print axioms depth
#print axioms after

end Torus.Pencil.Fuse.Arbor
