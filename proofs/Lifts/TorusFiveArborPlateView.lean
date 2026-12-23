import TorusFiveArborPlateAxes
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

noncomputable def box (E:Finset ι) (f:ι→Point) (i:ι):Finset ι:=
  E.filter fun j=>Along f 3 i j

def stripe (E:Finset ι) (f:ι→Point) (d:Option (ZMod 3)) (i:ι):Finset ι:=
  group E (side f d) (residue (side f d) i)

def crossCount (E:Finset ι) (f:ι→Point) (i:ι) (d:Option (ZMod 3)):ℕ:=
  (other (stripe E f d i) (first f d) (residue (first f d) i)).card

def tag (f:ι→Point) (d:Option (ZMod 3)):=reduced (side f d)

theorem mem_box : j∈box E f i ↔ j∈E ∧ Along f 3 i j:=mem_filter

theorem mem_stripe : j∈stripe E f d i ↔ j∈E ∧ residue (side f d) j=residue (side f d) i:=mem_group

theorem box_eq (d:Option (ZMod 3)) (i:ι):
    box E f i=group (stripe E f d i) (first f d) (residue (first f d) i):=by
  ext j
  rw [mem_box,level_one d,mem_group,mem_stripe]
  grind

theorem stripe_eq (D:residue (side f d) j=residue (side f d) i):
    stripe E f d j=stripe E f d i:=by rw [stripe,D,stripe]

theorem projected (C:Cap 27 27 f) (d:Option (ZMod 3)) (i:ι):
    Clear 3 2 (first f d) (tag f d) (stripe E f d i):=by
  apply Seen.clear _ C
  have B (j) (J:j∈stripe E f d i):side f d i%3+3*tag f d j=side f d j:=by
    have Q:side f d j%3=side f d i%3:=
      Int.modEq_iff_dvd.mpr (residue_eq.mp (mem_stripe.mp J).2)
    rw [←Q,tag,reduced,Int.emod_add_mul_ediv]
  cases d with
  | none=>
    refine ⟨(side f none i%3,0),(0,1),(3,0),by decide,by decide,?_⟩
    intro j J
    have V:=B j J
    simp only [side] at V
    simp only [first,side,mul_zero,add_zero,zero_add,mul_one,mul_comm (tag f none j) 3,V]
    exact ⟨Int.ModEq.refl _,Int.ModEq.refl _⟩
  | some r=>
    refine ⟨(0,side f (some r) i%3),(1,r.val),(0,3),by decide,by decide,?_⟩
    intro j J
    simp only [first,mul_zero,add_zero,zero_add,mul_one]
    refine ⟨Int.ModEq.refl _,?_⟩
    apply congrArg (fun x:ℤ=>x%27)
    have T:=B j J
    change _ = (f j).2-r.val*(f j).1 at T
    linear_combination -T

end Plate

end Torus.Compression.Pivot.Majority.Rays.Fan
