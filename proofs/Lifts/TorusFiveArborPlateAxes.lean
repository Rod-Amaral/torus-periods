import TorusFiveArborPlateRare
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}

namespace Plate
open Torus.Tree
variable {i j l x y:ι} {S T U V:Finset ι} {α β γ μ ν ξ:ZMod 3} {f:ι→Point}

open Torus.Compression.SectionLine
variable {d:Option (ZMod 3)} {r:ZMod 3} {L:ℕ}

def first (f:ι→Point) (d:Option (ZMod 3)) (i:ι):ℤ:=
  match d with
  | none => (f i).2
  | some _ => (f i).1

def side (f:ι→Point) (d:Option (ZMod 3)) (i:ι):ℤ:=
  match d with
  | none => (f i).1
  | some t => (f i).2-t.val*(f i).1

def Along (f:ι→Point) (L:ℕ) (i j:ι):Prop:=
  (L:ℤ)∣(f j).1-(f i).1 ∧ (L:ℤ)∣(f j).2-(f i).2

theorem along_iff (d:Option (ZMod 3)):
    Along f L i j ↔ (L:ℤ)∣first f d j-first f d i ∧ (L:ℤ)∣side f d j-side f d i:=by
  cases d with
  | none=>exact and_comm
  | some r=>
    simp only [Along,first,side,sub_sub_sub_comm,←mul_sub]
    apply and_congr_right
    intro W
    exact (dvd_sub_left (dvd_mul_of_dvd_right W _)).symm

theorem level_one (d:Option (ZMod 3)):
    Along f 3 i j ↔ residue (first f d) i=residue (first f d) j ∧
      residue (side f d) i=residue (side f d) j:=by
  rw [along_iff d,residue_eq,residue_eq];rfl

theorem level_two (d:Option (ZMod 3)):
    Along f 9 i j ↔ depth (first f d) i=depth (first f d) j ∧
      depth (side f d) i=depth (side f d) j:=by
  rw [along_iff d,depth_eq,depth_eq];rfl

theorem Along.refl (f:ι→Point) (L:ℕ) (i:ι):Along f L i i:=by simp [Along]

theorem Along.rev (K:Along f L i j):Along f L j i:=
  ⟨by rw [←neg_sub];exact dvd_neg.mpr K.1,by rw [←neg_sub];exact dvd_neg.mpr K.2⟩

theorem Along.join (K:Along f L i j) (Q:Along f L j l):Along f L i l:=
  ⟨by simpa using dvd_add Q.1 K.1,by simpa using dvd_add Q.2 K.2⟩

theorem Along.pick (K:Along f L i j):
    ∃d:Option (ZMod 3),(3:ℤ)*L∣side f d j-side f d i:=by
  obtain ⟨a,A⟩:=K.1
  obtain ⟨b,B⟩:=K.2
  by_cases P:(a:ZMod 3)=0
  · have D:= (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp P
    exact ⟨none,by rw [side,side,A,mul_comm (3:ℤ)]; exact mul_dvd_mul_left _ D⟩
  let t:ZMod 3:=b/a
  have E:((3:ℕ):ℤ)∣b-t.val*a:=by
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,
      ZMod.natCast_zmod_val]
    exact div_mul_cancel₀ _ P
  obtain ⟨w,W⟩:=E
  refine ⟨some t,w,?_⟩
  rw [side,side,sub_sub_sub_comm,←mul_sub,A,B]
  rw [Nat.cast_ofNat] at W
  linear_combination (L:ℤ)*W

end Plate

end Torus.Compression.Pivot.Majority.Rays.Fan
