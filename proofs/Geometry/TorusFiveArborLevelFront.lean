import TorusFiveArborLevelThirteen
import TorusFiveArborGainUniform
namespace Torus.Pencil.Trio.Gain.Front
open Finset Torus.Tree Torus.Square Torus.Pencil.Arbor.Depth
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

def part (a d:ℕ) (z:ℕ→ℤ) (x:ℕ):ℕ:=
  gap a d (1:T) z x+gap a d (2:T) z x

def start (a:ℕ) (z:ℕ→ℤ) (x:ℕ):ℕ:=
  part a 0 z x+part a 1 z x+part a 2 z x

theorem partChild (lip:Lip 3 z) (i:T) (a d x:ℕ):
    3*part a d (child z i) x≤part (a+1) d z (put i x):=by
  rw [part,part,mul_add]
  exact Nat.add_le_add (gap_branch lip i a d x 1) (gap_branch lip i a d x 2)

theorem startChild (lip:Lip 3 z) (i:T) (a x:ℕ):
    3*start a (child z i) x≤start (a+1) z (put i x):=by
  rw [start,start,mul_add,mul_add]
  exact Nat.add_le_add (Nat.add_le_add (partChild lip i a _ _) (partChild lip i a _ _))
    (partChild lip i a _ _)

structure Low (b:ℕ) (z:ℕ→ℤ):Prop where
  good:Feasible 3 3 (b+4) z
  live:¬Quiet 3 3 z
  bound:∀x<3^3,waste 3 3 b z x≤17
  early:∀x<3^3,start 3 z x≤12

theorem Low.false6 (H:Low b z) (P:Shortfall 3 2 b 6 z):False:=by
  obtain ⟨x,hx,L⟩:=P
  have:=H.bound x hx
  norm_num at L
  omega

theorem Low.slice4 (H:Low b z) (i:T):Shortfall 3 1 b 4 (child z i):=by
  have V:Feasible 3 (0+2) (0+2+(b+1)) (child z i):=by
    rw [show 0+2+(b+1)=b+3 by omega];exact H.good.restrict i
  exact V.short2 (by decide)

theorem Low.flat (H:Low b z):¬Active (root 3 z):=by
  intro V
  obtain ⟨i,l,li,e⟩:=H.good.duplicate (by decide)
  exact H.false6 ((Shortfall.active H.good V li e (H.slice4 i)).weak (by decide))

theorem Low.row (H:Low b z) (i:T):Slim b (child z i):=by
  refine ⟨H.good.restrict i,fun Q=>?_,?_⟩
  · exact H.false6 ((Shortfall.exit H.good H.live H.flat Q (H.slice4 i)).weak (by decide))
  intro x hx
  have:=H.bound _ (put_lt i hx)
  have J:=waste_branch H.good.lip i 2 b x
  norm_num at J
  omega

theorem Low.two (H:Low b z):Prefix 3 3 2 z:=by
  intro x hx y hy
  obtain ⟨i,u,U,rfl⟩:=breakdown hx
  obtain ⟨l,v,V,rfl⟩:=breakdown hy
  have B (s:T):Prefix 3 2 1 (child z s):=fixed_low (H.row s).good.lip (H.row s).flat 1
  have E:z (put i 0)≡z (put l 0) [ZMOD (3:ℤ)^2]:=by
    by_cases li:l=i
    · rw [li]
    exact H.good.live_next (H.row i).live (by decide:0<1) (B i) (B l) li
      (Int.modEq_iff_dvd.mpr (fixed_low H.good.lip H.flat 2 _ (put_lt i (by decide:0<3^2))
        _ (put_lt l (by decide:0<3^2))))
  exact Int.modEq_iff_dvd.mp (((B i).mod_put H.good.lip U (by decide)).trans
    (E.trans ((B l).mod_put H.good.lip V (by decide)).symm))

#print axioms Low.two

end Torus.Pencil.Trio.Gain.Front
