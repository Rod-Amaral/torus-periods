import TorusFiveArborExtend
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

variable {f:ℕ→K} {e:K}

theorem digitCharge (L:Lip 3 z) (i j k l r:K) (x y:ℕ):
    matchAt 3 2 0 r ((put l (put j (put k y)):ℤ)-put i x)
        (z (put l (put j (put k y)))-z (put i x)) ↔
    matchAt 3 2 0 r ((put l (put j (put k 0)):ℤ)-put i x)
        (z (put l (put j (put k 0)))-z (put i x)):=by
  have E:((put l (put j (put k y)):ℤ)) ≡ put l (put j (put k 0)) [ZMOD (3:ℤ)^3]:=by
    rw [Int.modEq_iff_dvd,dx,dx,dx];norm_num;exact ⟨(y:ℤ),by ring⟩
  have P:z (put l (put j (put k y))) ≡ z (put l (put j (put k 0))) [ZMOD (3:ℤ)^3]:=
    Int.modEq_iff_dvd.mpr (L (Int.modEq_iff_dvd.mp E))
  have U:=P.sub_right (z (put i x))
  have V:=(E.sub_right (put i x)).mul_left ((3:ℤ)^2*r.val)
  exact ⟨fun T=>(U.symm.trans T).trans V,fun T=>(U.trans T).trans V.symm⟩

theorem chargeNine (L:Lip 3 z) (i r:K) (x:ℕ):9∣Torus.Tree.cross 4 2 r z i x:=by
  apply dvd_sum
  intro l _
  rw [sum_digits 3 3]
  apply dvd_sum
  intro j _
  rw [sum_digits 3 2]
  apply dvd_sum
  intro k _
  simp only [digitCharge L i j k l r x,sum_const,card_range,smul_eq_mul]
  exact dvd_mul_right _ _

def margins (C:Policy 3) :Prop:=∀x<3^5,3∣C x 2 1 ∧ 3∣C x 2 2 ∧ 153≤C x 2 1+C x 2 2

theorem marginBound (H:Site 3 5 B z C) (P:Prefix 3 5 2 z) (Q:margins C)
    (V:Tint 3 5 2 z f) (W:∀l:K,offOne 2 (f ∘ put l) e) (hx:x<81) (E:f (put i x)=e):
    45≤next4 z C i x 2 1+next4 z C i x 2 2:=by
  have T:=neighbors_cap (a:=2) V P hx E (fun l=>(offOne.vote (W l)).1)
  have D:=chargeNine H.ok.lip i 1 x
  have F:=chargeNine H.ok.lip i 2 x
  obtain ⟨A,J,U⟩:=Q _ (put_lt i hx)
  norm_num at T
  unfold next4 Torus.Pencil.Arbor.next
  omega

#print axioms marginBound

end Torus.Pencil.Fuse.Arbor
