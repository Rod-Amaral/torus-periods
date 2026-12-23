import TorusFiveWingAnomaly
import TorusFiveCodeActive
import TorusFiveNextPair
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def trim (z:ℕ→ℤ) (x:ℕ):=z x%((3:ℤ)^8)
def refval (z:ℕ→ℤ) (h i:K):=z (put h (put i 0))

theorem reduction (z:ℕ→ℤ) (x:ℕ) (e:d≤8):
    trim z x ≡ z x [ZMOD (3:ℤ)^d]:=(Int.mod_modEq _ ((3:ℤ)^8)).of_dvd (pow_dvd_pow _ e)

theorem nine (C:∀j k:K,z (addr h i j k) ≡ p [ZMOD (3:ℤ)^d]):hits z h i p d=9:=by
  simp [hits,C,ZMod.card]

theorem hue (H:Feasible 3 4 9 z) (h i l v:K) (x:ℕ) (u:K)
    (C:Trio.color z l v=Trio.color z h i+u):
    z (put l (put v x)) ≡ augment (refval z h i) 1 u [ZMOD 9]:=by
  have E:root 3 z l=root 3 z h:=Classical.byContradiction fun g=>Trio.no_first_trit H ⟨l,h,g⟩
  have W:child z l (put v x) ≡ child z h (put i 0)+(u.val:ℤ) [ZMOD (3:ℕ)]:=by
    rw [←ZMod.intCast_eq_intCast_iff,Int.cast_add,residue (Lip.sub H.lip l),residue (Lip.sub H.lip h),
        Int.cast_natCast,ZMod.natCast_zmod_val]
    exact C
  rw [digit_div H.lip l,E,augment,refval,digit_div H.lip h,pow_one,show ((3:ℕ):ℤ)=3 by rfl,
      add_assoc _ _ (3*(u.val:ℤ)),←mul_add]
  exact ((Int.ModEq.mul_left' (c:=(3:ℤ)) W).add_left _)

theorem equal_hue (H:Feasible 3 4 9 z)
    (C:Trio.color z l v=Trio.color z h i):
    hits (trim z) l v (refval z h i) 2=9:=by
  refine nine fun j k=>(reduction z _ (by decide:2≤8)).trans ?_
  have S:=hue H h i l v (put j k.val) 0 (by rw [add_zero,C])
  simp only [augment,ZMod.val_zero,Nat.cast_zero,mul_zero,add_zero] at S
  exact S

theorem unequal_hue (H:Feasible 3 4 9 z)
    (C:Trio.color z l v≠Trio.color z h i):
    hits (trim z) l v (refval z h i) 2=0 ∧
    (tag (trim z) l v (refval z h i) 1 1=9 ∨ tag (trim z) l v (refval z h i) 1 2=9):=by
  let u:=Trio.color z l v-Trio.color z h i
  have N:u≠0:=sub_ne_zero.mpr C
  have G (j k:K):trim z (addr l v j k) ≡ augment (refval z h i) 1 u [ZMOD (3:ℤ)^2]:=
    (reduction z _ (by decide:2≤8)).trans
      (hue H h i l v (put j k.val) u (by unfold u;ring))
  have J:tag (trim z) l v (refval z h i) 1 u=9:=nine G
  have U (j k:K):¬trim z (addr l v j k) ≡ refval z h i [ZMOD (3:ℤ)^2]:=by
    intro W
    have D:=Int.modEq_iff_dvd.mp (W.symm.trans (G j k))
    simp only [augment,add_sub_cancel_left] at D
    rcases digits u with F|F|F
    · contradiction
    · rw [F] at D;exact (by decide:¬(3:ℤ)^2 ∣ 3^1*((1:K).val:ℤ)) D
    rw [F] at D;exact (by decide:¬(3:ℤ)^2 ∣ 3^1*((2:K).val:ℤ)) D
  refine ⟨by simp only [hits,U,↓reduceIte,sum_const_zero],?_⟩
  rcases digits u with F|F|F
  · contradiction
  · left;exact F ▸ J
  right;exact F ▸ J

#print axioms hue
#print axioms unequal_hue

end Torus.Pencil.Fuse.Wing
