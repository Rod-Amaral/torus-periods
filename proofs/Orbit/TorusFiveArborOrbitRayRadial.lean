import TorusFiveArborOrbitRayOccupied
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}


def radius (i:Fin 8):Point:=
  if i.val%4=3 then (0,i.val/4+1) else ((i.val/4+1:ℕ),((i.val/4+1)*(i.val%4):ℕ))

def tint (i:Fin 8):Fin 4:=⟨i.val%4,Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 1300000 in
theorem radial : ∀i j k:Fin 8,i≠j→i≠k→j≠k→
    det (xy 3 (radius i)) (xy 3 (radius j)) (xy 3 (radius k))=0→
    tint i≠tint j ∧ tint i≠tint k ∧ tint j≠tint k:=by decide +kernel

theorem four_paint (L:N≤8):Paint 3 3 4 N:=by
  let e:Fin N→Fin 8:=Fin.castLE L
  have E:Function.Injective e:=fun _ _ X=>Fin.ext (congrArg (fun i:Fin 8=>i.val) X)
  exact ⟨radius ∘ e,tint ∘ e,fun _ _ _ a v r h=>radial _ _ _ (E.ne a) (E.ne v) (E.ne r)
    ((plane_det Nat.prime_three _ _ _).mp h)⟩

def paintSize (b t:ℕ):=if b=0 ∧ t=4 then 8 else fullLimit b t

theorem plane_best (H:Paint 3 3 t N) (T:2≤t):N≤paintSize 0 t:=by
  obtain ⟨f,w,Q⟩:=H
  have B:=plane_alts Q T
  rw [Fintype.card_fin] at B
  by_contra! L
  have V:9≤N ∧ 4≤(rich univ w 2).card:=by
    unfold paintSize fullLimit limit at L
    rw [pow_zero] at L
    split_ifs at L <;>omega
  have D:=full_plane Q (by rw [Fintype.card_fin];exact V.1) V.2
  have Z:=D.best
  rw [Fintype.card_fin] at Z
  unfold paintSize at L
  unfold fullLimit limit at L Z
  rw [pow_zero] at L Z
  split_ifs at L Z <;>omega

theorem all_paint (b t N:ℕ) (T:2≤t):Paint 3 (3^(b+1)) t N ↔ N≤paintSize b t:=by
  by_cases D:b=0
  · subst b
    refine ⟨fun H=>plane_best H T,fun L=>?_⟩
    unfold paintSize at L
    split at L
    · rename_i E
      obtain ⟨_,rfl⟩:=E
      exact four_paint L
    exact ((exact_packing _ _ _).mpr L).paint
  simpa [paintSize,D] using (paint_iff (b:=b) (N:=N) (Nat.pos_of_ne_zero D) T)

end Torus.Near.Trit
