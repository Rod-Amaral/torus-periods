import TorusFiveArborWindowEvery
import TorusFiveArborWindowLift
namespace Torus.Branch
open Finset
open scoped Classical
variable {p a b k h r m n:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι:Type} {X Y Z:ι→ℤ} {V:Finset ι} {E:ι→ι→ι→Prop} {i j l:ι}

namespace Colors
local notation "F" => ZMod p
variable {c f g:ι→ZMod p} {W:Finset ι}

theorem translate (H:Fits p E X V b) (t:F)
    (Q:∀i∈V,digit p Y i=digit p X i+t):Fits p E Y V b:=by
  obtain ⟨Z,T⟩:=H
  have K {j i:ι} (I:i∈V) (J:j∈V):Y j-Y i≡ X j-X i [ZMOD (p^1:ℕ)]:=by
    rw [pow_one,←ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_sub]
    change digit p Y j-digit p Y i=digit p X j-digit p X i
    rw [Q j J,Q i I,add_sub_add_right_eq_sub]
  refine ⟨Z,?_⟩
  rintro i I j J l L A ⟨u,v,x,y,R,S,B,C⟩
  exact T _ I _ J _ L A ⟨u,v,x,y,(K I J).symm.trans R,S,(K I L).symm.trans B,C⟩

theorem along (H:Fits p E X V b) (T:Family E V (digit p X) f)
    (t:F) (Q:∀i∈V,digit p Y i=digit p X i+t*f i):Fits p E Y V (b+1):=by
  apply lift (f:=f)
  · intro r i I j J l L A
    simpa only [Q j J,Q i I,Q l L,add_mul,add_assoc] using T (t+r) _ I _ J _ L A
  intro r
  apply translate (down H (filter_subset _ _)) (t*r)
  intro i I
  exact (Q i (mem_filter.mp I).1).trans (by rw [(mem_filter.mp I).2])

theorem binary (H:Fits 2 E X V b) (T:Proper E V (digit 2 Y)):Fits 2 E Y V (b+1):=by
  let f:=digit 2 Y-digit 2 X
  apply along H (f:=f) _ 1
  · intro i _
    simp [f]
  intro t
  have h:t=0 ∨ t=1:=by revert t;decide
  rcases h with rfl|rfl
  · simpa using side H.choose_spec
  simpa [f] using T

#print axioms along
#print axioms binary

end Colors

end Torus.Branch
