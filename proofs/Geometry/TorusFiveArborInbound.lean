import TorusFiveArborFamily
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem match_child (F:Family z B C p) (x y:ℕ) (i j r:K):
    matchAt 3 3 0 r ((put j y:ℤ)-put i x) (z (put j y)-z (put i x)) ↔
      child z j y ≡ augment (child z i x) 2 (r*(j-i)) [ZMOD (3:ℤ)^3]:=by
  have E:=weight_tag (s:=0) 2 (child z i x) (child z j y) ((put j y:ℤ)-put i x) r
  simp only [pow_zero,one_mul,Int.cast_sub,Int.cast_natCast,put_cast,add_zero] at E
  rw [←E,splitRoot F.pre F.site.ok.lip]
  unfold matchAt
  norm_num
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd]
  constructor
  · rintro ⟨k,H⟩
    exact ⟨k,by linarith⟩
  rintro ⟨k,H⟩
  exact ⟨k,by linarith⟩

theorem group_change (E:p≡q [ZMOD (3:ℤ)^d]) (z:ℕ→ℤ):
    group z p d=group z q d:=by
  exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>hits_eq _ _ _ _ E

def weightAt (z:ℕ→ℤ) (p:ℤ) (i u:K):=votes (design (child z i) p) u

set_option maxHeartbeats 600000
theorem Family.inbound (F:Family z B C p) (E:child z i x ≡ augment p 2 u [ZMOD (3:ℤ)^3])
    (N:j≠i) (r:K):
    (∑y∈range (3^4),if j≠i ∧ matchAt 3 3 0 r ((put j y:ℤ)-put i x)
        (z (put j y)-z (put i x)) then 1 else 0)=
        3*weightAt z p j (u+r*(j-i)):=by
  have P:(augment (child z i x) 2 (r*(j-i))) ≡ augment p 2 (u+r*(j-i)) [ZMOD (3:ℤ)^3]:=
    (E.add_right _).trans (aug_plus p 2 u (r*(j-i)))
  rw [weightAt,←(F.level j).tally,←group_change P,group_eq]
  refine sum_congr (show range (3^4)=range 81 from rfl) ?_
  intro y _
  split
  next V=>exact (ite_eq_left ((match_child F x y i j r).mp V.2)).symm
  next V=>exact (ite_eq_right (fun T=>V ⟨N,(match_child F x y i j r).mpr T⟩)).symm

#print axioms Family.inbound

end Torus.Pencil.Fuse.Arbor
