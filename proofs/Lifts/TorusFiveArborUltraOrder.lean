import TorusFiveArborUltraDual
import TorusFiveArborPivotSelect
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

namespace Threshold
variable {X Y:ι→ι→ℕ} {c:ι→ℕ} {x y a b:ι}


variable {p m d h j:ℕ} {F G:ι→ℤ}


def depth (p m:ℕ) (F:ι→ℤ) (x y:ι) :=
  Nat.findGreatest (fun j=>(p:ℤ)^j∣F y-F x) m

theorem depth_le (p m:ℕ) (F:ι→ℤ) (x y:ι) : depth p m F x y≤m :=
  Nat.findGreatest_le (P:=fun j=>(p:ℤ)^j∣F y-F x) _

theorem depth_dvd (p m:ℕ) (F:ι→ℤ) (x y:ι) : (p:ℤ)^depth p m F x y∣F y-F x :=
  Nat.findGreatest_spec (P:=fun j=>(p:ℤ)^j∣F y-F x) (Nat.zero_le m) (by simp)

theorem deep (L:j≤m) : j≤depth p m F x y ↔ (p:ℤ)^j∣F y-F x :=
  ⟨fun B=>(pow_dvd_pow _ B).trans (depth_dvd _ _ _ _ _),
    fun B=>Nat.le_findGreatest (P:=fun j=>(p:ℤ)^j∣F y-F x) L B⟩

theorem depth_top (p m:ℕ) (F:ι→ℤ) (x:ι) : depth p m F x x=m :=
  le_antisymm (depth_le _ _ _ _ _) ((deep le_rfl).mpr (by simp))

theorem depth_tree (p m:ℕ) (F:ι→ℤ): Tree (depth p m F) := by
  have K (x y:ι):depth p m F x y ≤ depth p m F y x:=by
    apply (deep (depth_le p m F x y)).mpr
    rw [←neg_sub]
    exact dvd_neg.mpr (depth_dvd _ _ _ _ _)
  refine ⟨fun x y=>le_antisymm (K _ _) (K _ _),?_⟩
  intro u v w
  have M: min (depth p m F u v) (depth p m F v w) ≤ m:=
    (min_le_left _ _).trans (depth_le _ _ _ _ _)
  apply (deep M).mpr
  have B:=(deep (x:=u) (y:=v) (F:=F) (p:=p) M).mp (min_le_left _ _)
  have C:=(deep (x:=v) (y:=w) (F:=F) (p:=p) M).mp (min_le_right _ _)
  simpa only [sub_add_sub_cancel] using dvd_add C B

def Touch (p m:ℕ) (F G:ι→ℤ) (c:ι→ℕ) (u v:ι):Prop :=
  ∀j≤m,(p:ℤ)^j∣F v-F u → (p:ℤ)^(j+max (c u) (c v))∣G v-G u

theorem touch (H:∀u,c u≤d) :
    Touch p m F G c=Conflict (depth p m F) (depth p (m+d) G) c :=by
  funext u v
  apply propext
  have L:=Nat.add_le_add (depth_le p m F u v) (max_le (H u) (H v))
  rw [Conflict,deep L]
  exact ⟨fun K=>K _ (depth_le _ _ _ _ _) (depth_dvd _ _ _ _ _),
    fun K _ J U=>(pow_dvd_pow _ (Nat.add_le_add_right ((deep J).mpr U) _)).trans K⟩

end Threshold

end Torus.Decomposition
