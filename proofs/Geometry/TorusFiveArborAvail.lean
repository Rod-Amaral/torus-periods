import TorusFiveArborReserve
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def avail (z:ℕ→ℤ) (C:Policy 3) (h:K) (p:ℤ) (d:ℕ) (r:K):=
    (fund z C p d r - farther z h p d r)/3

def remain (z:ℕ→ℤ) (C:Policy 3) (h:K) (p:ℤ) (d:ℕ):=
    (297-paid z C p (d+1)-farther z h p d 0)/3

def slack (x a:ℕ) := (x-a)/3

theorem sameFund (z:ℕ→ℤ) (C:Policy 3) (d:ℕ) (r:K) (E:p ≡q [ZMOD (3:ℤ)^d]):
    fund z C p d r=fund z C q d r:=by
  simp only [fund,show ∀ x:ℕ,z x ≡p [ZMOD (3:ℤ)^d] ↔ z x ≡q [ZMOD (3:ℤ)^d] from
    fun _=>⟨fun U=>U.trans E,fun U=>U.trans E.symm⟩]

theorem fresh (z:ℕ→ℤ) (C:Policy 3) (p:ℤ) (d:ℕ) (r u:K) :
    fund z C (augment p (d+1) u) d r=fund z C p d r:=by
  apply sameFund
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-3*u.val,?_⟩
  unfold augment
  ring

theorem nextRoom (z:ℕ→ℤ) (C:Policy 3) (h i:K) (p:ℤ) (d:ℕ) (u r:K):
    roomAt z C h i (augment p (d+1) u) d r=
    slack (avail z C h p d r) (beam (counts z h p (d+1)) i u r):=by
  unfold roomAt avail slack
  rw [fresh,at_digit]
  omega

theorem availableBeam (cap:Plan z B C) (g:d≤B) (r:K) (nr:r≠0)
    (E:ActiveAt z h i (augment p (d+1) u) d):
    beam (counts z h p (d+1)) i u r≤avail z C h p d r ∧
    farther z h p d r+3*avail z C h p d r≤fund z C p d r:=by
  have P:=creditAt cap g E r (.inl nr)
  rw [at_digit,fresh] at P
  unfold avail
  omega

theorem nine (z:ℕ→ℤ) (C:Policy 3) (h:K) (p:ℤ) (d:ℕ) (r:K):
    avail z C h p d r≤9:=by
  have:=low_fund z C p d r
  unfold avail
  omega

#print axioms availableBeam

end Torus.Pencil.Fuse.Arbor
